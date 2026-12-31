module

public import YMFlow.M2.Proofs.Comparison.Gauss
import YMFlow.Lib.Misc.XU1

/-!
# p.comparison: the local Lipschitz bound for the Gaussian average

If two coarse fields `B`, `B'` differ by at most `δ` at the links within distance `ρ` of `e` (and by at
most `M` everywhere), the fine fields `JB + Z`, `JB' + Z` differ by a small amount near `b e`
(`J_act_sub_le`), and the derivatives of `B ↦ E[Σ_i r_i(JB+Z)]` at `e, es` differ by little
(`gauss_lip`): near `b e` by `lip_family`, far from `b e` by the decay of `J`.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory YMFlow

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ}

theorem far_coarse {b : ℕ} (hb : 1 ≤ b) {ρ : ℝ} (e g f : Link ℤ) (hg : ¬ (ldist e g : ℝ) < ρ)
    (hf : (pdist f.1 (coarseZ b e.1) : ℝ) ≤ ρ / 2) :
    ρ / 2 ≤ (pdist f.1 (coarseZ b g.1) : ℝ) := by
  have h1 := YMFlow.Lib.LatticeSym.pdist_le_coarse hb e.1 g.1
  have h2 := YMFlow.Lib.LatticeSym.pdist_triangle (coarseZ b e.1) f.1 (coarseZ b g.1)
  have h3 := YMFlow.Lib.LatticeSym.pdist_comm' (coarseZ b e.1) f.1
  have h4 : (pdist e.1 g.1 : ℝ) ≤ pdist f.1 (coarseZ b e.1) + pdist f.1 (coarseZ b g.1) := by
    rw [← h3]; exact_mod_cast h1.trans h2
  simp only [ldist, not_lt] at hg
  linarith

/-- Near `b e` the fine fields `JB` and `JB'` differ little. -/
theorem J_act_sub_le {J : Kern} {b : ℕ} (hb : 1 ≤ b) {cJ CJ : ℝ} (hcJ : 0 < cJ)
    (hJ : ∀ f e, |J f e| ≤ CJ * Real.exp (-(cJ * pdist f.1 (coarseZ b e.1))))
    {B B' : Field ℤ (Lie N)} (hB : ∀ f, Summable fun g => ‖J f g • B g‖)
    (hB' : ∀ f, Summable fun g => ‖J f g • B' g‖)
    (e : Link ℤ) {ρ δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hBB : ∀ g, (ldist e g : ℝ) < ρ → ‖B g - B' g‖ ≤ δ) (hBM : ∀ g, ‖B g - B' g‖ ≤ M)
    (f : Link ℤ) (hf : (pdist f.1 (coarseZ b e.1) : ℝ) ≤ ρ / 2) :
    ‖J.act B f - J.act B' f‖ ≤
      (δ + M * Real.exp (-(cJ * ρ / 4))) *
        (CJ * (Real.exp (cJ / 2 * b) * YMFlow.Lib.Series.Sρ (cJ / 2))) := by
  have hCJ : 0 ≤ CJ :=
    nonneg_of_mul_nonneg_left ((abs_nonneg (J f e)).trans (hJ f e)) (Real.exp_pos _)
  set R := ENNReal.ofReal CJ * ENNReal.ofReal (Real.exp (cJ / 2 * b) * YMFlow.Lib.Series.Sρ (cJ / 2))
  have hsub : J.act B f - J.act B' f = ∑' g, J f g • (B g - B' g) := by
    unfold Kern.act
    rw [← (hB f).of_norm.tsum_sub (hB' f).of_norm]
    simp only [smul_sub]
  have hrow0 : ∑' g : Link ℤ, ‖J f g‖ₑ ≤ R := by
    have h := row_w_le hb hcJ hJ (κ := 0) (by linarith) f
    simp only [mul_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h
    exact h
  have hrow1 : ∑' g : Link ℤ, ENNReal.ofReal (Real.exp (cJ / 2 * pdist f.1 (coarseZ b g.1))) *
      ‖J f g‖ₑ ≤ R := by
    have h := row_w_le hb hcJ hJ (κ := cJ / 4) (by linarith) f
    have he : 2 * (cJ / 4) = cJ / 2 := by ring
    simp only [he] at h
    exact h
  have hpt : ∀ g, ‖J f g‖ₑ * ‖B g - B' g‖ₑ ≤
      ENNReal.ofReal δ * ‖J f g‖ₑ + ENNReal.ofReal (M * Real.exp (-(cJ * ρ / 4))) *
        (ENNReal.ofReal (Real.exp (cJ / 2 * pdist f.1 (coarseZ b g.1))) * ‖J f g‖ₑ) := by
    intro g
    by_cases hg : (ldist e g : ℝ) < ρ
    · refine le_trans ?_ le_self_add
      rw [mul_comm, ← ofReal_norm]
      gcongr
      exact hBB g hg
    · refine le_trans ?_ le_add_self
      have hfar := far_coarse hb e g f hg hf
      have hb1 : ‖B g - B' g‖ ≤ M * Real.exp (-(cJ * ρ / 4)) *
          Real.exp (cJ / 2 * pdist f.1 (coarseZ b g.1)) := by
        rw [mul_assoc, ← Real.exp_add]
        have ht : 0 ≤ -(cJ * ρ / 4) + cJ / 2 * pdist f.1 (coarseZ b g.1) := by nlinarith
        have h1 := Real.add_one_le_exp (-(cJ * ρ / 4) + cJ / 2 * pdist f.1 (coarseZ b g.1))
        nlinarith [mul_le_mul_of_nonneg_left h1 hM, hBM g]
      calc ‖J f g‖ₑ * ‖B g - B' g‖ₑ ≤ ‖J f g‖ₑ * ENNReal.ofReal (M * Real.exp (-(cJ * ρ / 4)) *
            Real.exp (cJ / 2 * pdist f.1 (coarseZ b g.1))) := by
            rw [← ofReal_norm (B g - B' g)]; gcongr
        _ = _ := by
            rw [ENNReal.ofReal_mul (mul_nonneg hM (Real.exp_pos _).le)]; ring
  have hE : ‖J.act B f - J.act B' f‖ₑ ≤
      ENNReal.ofReal ((δ + M * Real.exp (-(cJ * ρ / 4))) *
        (CJ * (Real.exp (cJ / 2 * b) * YMFlow.Lib.Series.Sρ (cJ / 2)))) := by
    rw [hsub]
    calc _ ≤ ∑' g, ‖J f g • (B g - B' g)‖ₑ := enorm_tsum_le_tsum_enorm
      _ = ∑' g, ‖J f g‖ₑ * ‖B g - B' g‖ₑ := by simp only [enorm_smul]
      _ ≤ ∑' g, (ENNReal.ofReal δ * ‖J f g‖ₑ + ENNReal.ofReal (M * Real.exp (-(cJ * ρ / 4))) *
            (ENNReal.ofReal (Real.exp (cJ / 2 * pdist f.1 (coarseZ b g.1))) * ‖J f g‖ₑ)) :=
          ENNReal.tsum_le_tsum hpt
      _ = ENNReal.ofReal δ * ∑' g, ‖J f g‖ₑ + ENNReal.ofReal (M * Real.exp (-(cJ * ρ / 4))) *
            ∑' g, ENNReal.ofReal (Real.exp (cJ / 2 * pdist f.1 (coarseZ b g.1))) * ‖J f g‖ₑ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal δ * R + ENNReal.ofReal (M * Real.exp (-(cJ * ρ / 4))) * R := by
          gcongr
      _ = _ := by
          rw [← add_mul, ← ENNReal.ofReal_add hδ (mul_nonneg hM (Real.exp_pos _).le),
            ENNReal.ofReal_mul (add_nonneg hδ (mul_nonneg hM (Real.exp_pos _).le)),
            ENNReal.ofReal_mul hCJ]
  rw [← ofReal_norm] at hE
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (add_nonneg hδ (mul_nonneg hM (Real.exp_pos _).le))
    (mul_nonneg hCJ (mul_nonneg (Real.exp_pos _).le (Lib.Misc.Sρ_nonneg (by positivity)))))).1 hE

theorem tsum_pair_rearr {ι α : Type} (a : α → ℝ≥0∞) (G : ι → α → ℝ≥0∞) :
    ∑' p : ι × α, a p.2 * G p.1 p.2 = ∑' x, a x * ∑' i, G i x := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  dsimp only
  exact ENNReal.tsum_mul_left

theorem tsum_cons_prod {j' : ℕ} (J : Kern) (e : Link ℤ) (es : Fin j' → Link ℤ)
    (L : Link ℤ → ℝ≥0∞) :
    ∑' e' : Fin (j' + 1) → Link ℤ,
        (∏ k, ‖J (e' k) ((Fin.cons e es : Fin (j' + 1) → Link ℤ) k)‖ₑ) * L (e' 0) =
      (∑' f0, ‖J f0 e‖ₑ * L f0) * ∏ k, ∑' f, ‖J f (es k)‖ₑ := by
  rw [← (Fin.consEquiv fun _ : Fin (j' + 1) => Link ℤ).tsum_eq, ENNReal.tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun f0 => ?_
  rw [← YMFlow.Lib.Series.tsum_pi_prod j' (fun k f => ‖J f (es k)‖ₑ), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun tl => ?_
  have hc : (Fin.consEquiv fun _ : Fin (j' + 1) => Link ℤ) (f0, tl) = Fin.cons f0 tl := rfl
  rw [hc, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- **The local Lipschitz bound for the Gaussian average** (Step 4 of the proof of p.comparison for the
last part of `Ψ`). -/
theorem gauss_lip {ι : Type} {c C β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ}
    (hF : M2.EveryFieldFam c C β r)
    (hdep : ∀ i, ∃ X : Finset (Link ℤ), DependsOn (r i) (X : Set (Link ℤ)))
    (hc : 0 < c) (hC : 0 < C) (hβ : 0 < β)
    {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    (Z : Ω₀ → Field ℤ (Lie N)) (J : Kern) {b : ℕ} (hb : 1 ≤ b) {cJ CJ : ℝ} (hcJ : 0 < cJ)
    (hJ : ∀ f e, |J f e| ≤ CJ * Real.exp (-(cJ * pdist f.1 (coarseZ b e.1))))
    {B B' : Field ℤ (Lie N)} (hB : ∀ f, Summable fun g => ‖J f g • B g‖)
    (hB' : ∀ f, Summable fun g => ‖J f g • B' g‖)
    (e : Link ℤ) {ρ δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hBB : ∀ g, (ldist e g : ℝ) < ρ → ‖B g - B' g‖ ≤ δ) (hBM : ∀ g, ‖B g - B' g‖ ≤ M)
    {j' : ℕ} (hj : j' < 5) (es : Fin j' → Link ℤ) (Xs : Fin (j' + 1) → Lie N)
    (hXs : ∀ i, ‖Xs i‖ ≤ 1)
    (hI : ∀ i (e' : Fin (j' + 1) → Link ℤ),
      Integrable (fun ω => dirDeriv (r i) (J.act B + Z ω) e' Xs) P)
    (hI' : ∀ i (e' : Fin (j' + 1) → Link ℤ),
      Integrable (fun ω => dirDeriv (r i) (J.act B' + Z ω) e' Xs) P)
    (hs : Summable fun p : ι × (Fin (j' + 1) → Link ℤ) =>
      (∏ k, J (p.2 k) ((Fin.cons e es : Fin (j' + 1) → Link ℤ) k)) *
        ∫ ω, dirDeriv (r p.1) (J.act B + Z ω) p.2 Xs ∂P)
    (hs' : Summable fun p : ι × (Fin (j' + 1) → Link ℤ) =>
      (∏ k, J (p.2 k) ((Fin.cons e es : Fin (j' + 1) → Link ℤ) k)) *
        ∫ ω, dirDeriv (r p.1) (J.act B' + Z ω) p.2 Xs ∂P) :
    ‖(∑' p : ι × (Fin (j' + 1) → Link ℤ),
        (∏ k, J (p.2 k) ((Fin.cons e es : Fin (j' + 1) → Link ℤ) k)) *
          ∫ ω, dirDeriv (r p.1) (J.act B + Z ω) p.2 Xs ∂P) -
      ∑' p : ι × (Fin (j' + 1) → Link ℤ),
        (∏ k, J (p.2 k) ((Fin.cons e es : Fin (j' + 1) → Link ℤ) k)) *
          ∫ ω, dirDeriv (r p.1) (J.act B' + Z ω) p.2 Xs ∂P‖ₑ ≤
      ((ENNReal.ofReal CJ * ENNReal.ofReal (YMFlow.Lib.Series.Sρ (cJ / 2))) *
          (2 * ENNReal.ofReal (C * β ^ C * Real.exp (-(c * (ρ / 4)) / (1 + Real.log β ^ 2))) +
            ENNReal.ofReal ((δ + M * Real.exp (-(cJ * ρ / 4))) *
              (CJ * (Real.exp (cJ / 2 * b) * YMFlow.Lib.Series.Sρ (cJ / 2)))) *
              ENNReal.ofReal (C * β ^ C)) +
        2 * ENNReal.ofReal (C * β ^ C * (1 + 2 * (1 + Real.log β ^ 2) / c)) *
          ENNReal.ofReal (Real.exp (-(cJ / 2 * (ρ / 4)))) *
          (ENNReal.ofReal CJ * ENNReal.ofReal (YMFlow.Lib.Series.Sρ (cJ / 2)))) *
        (ENNReal.ofReal CJ * ENNReal.ofReal (YMFlow.Lib.Series.Sρ (cJ / 2))) ^ j' := by
  classical
  have hCJ : 0 ≤ CJ :=
    nonneg_of_mul_nonneg_left ((abs_nonneg (J e e)).trans (hJ e e)) (Real.exp_pos _)
  set E : Fin (j' + 1) → Link ℤ := Fin.cons e es with hE
  set Cw := ENNReal.ofReal CJ * ENNReal.ofReal (YMFlow.Lib.Series.Sρ (cJ / 2)) with hCw
  set δ' := (δ + M * Real.exp (-(cJ * ρ / 4))) *
    (CJ * (Real.exp (cJ / 2 * b) * YMFlow.Lib.Series.Sρ (cJ / 2))) with hδ'
  have hδ'0 : 0 ≤ δ' := mul_nonneg (add_nonneg hδ (mul_nonneg hM (Real.exp_pos _).le))
    (mul_nonneg hCJ (mul_nonneg (Real.exp_pos _).le (Lib.Misc.Sρ_nonneg (by positivity))))
  set lipB := 2 * ENNReal.ofReal (C * β ^ C * Real.exp (-(c * (ρ / 4)) / (1 + Real.log β ^ 2))) +
    ENNReal.ofReal δ' * ENNReal.ofReal (C * β ^ C) with hlipB
  set Mf := ENNReal.ofReal (C * β ^ C * (1 + 2 * (1 + Real.log β ^ 2) / c)) with hMf
  set Lf : Link ℤ → ℝ≥0∞ := fun f0 =>
    if (pdist f0.1 (coarseZ b e.1) : ℝ) < ρ / 4 then lipB else 2 * Mf with hLf
  -- the bound at one fine tuple, uniform in `ω`
  have hpt : ∀ (e' : Fin (j' + 1) → Link ℤ) (ω : Ω₀),
      ∑' i, ‖dirDeriv (r i) (J.act B + Z ω) e' Xs - dirDeriv (r i) (J.act B' + Z ω) e' Xs‖ₑ ≤
        Lf (e' 0) := by
    intro e' ω
    by_cases hn : (pdist (e' 0).1 (coarseZ b e.1) : ℝ) < ρ / 4
    · simp only [hLf, if_pos hn]
      have hAA : ∀ f, (ldist (e' 0) f : ℝ) < ρ / 4 →
          ‖(J.act B + Z ω) f - (J.act B' + Z ω) f‖ ≤ δ' := by
        intro f hf
        rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
        refine J_act_sub_le hb hcJ hJ hB hB' e hδ hM hBB hBM f ?_
        have h1 := YMFlow.Lib.LatticeSym.pdist_triangle f.1 (e' 0).1 (coarseZ b e.1)
        have h2 := YMFlow.Lib.LatticeSym.pdist_comm' f.1 (e' 0).1
        have h3 : (pdist f.1 (coarseZ b e.1) : ℝ) ≤ pdist f.1 (e' 0).1 + pdist (e' 0).1 (coarseZ b e.1) := by
          exact_mod_cast h1
        simp only [ldist] at hf
        rw [h2] at h3
        linarith
      have h := lip_family hF hdep hC hβ (J.act B + Z ω) (J.act B' + Z ω) (e' 0)
        (by linarith : (0 : ℝ) ≤ ρ / 4) hδ'0 hAA hj (Fin.tail e') Xs hXs
      rw [Fin.cons_self_tail] at h
      exact h
    · simp only [hLf, if_neg hn]
      calc _ ≤ ∑' i, (‖dirDeriv (r i) (J.act B + Z ω) e' Xs‖ₑ +
            ‖dirDeriv (r i) (J.act B' + Z ω) e' Xs‖ₑ) :=
            ENNReal.tsum_le_tsum fun i => enorm_sub_le
        _ = (∑' i, ‖dirDeriv (r i) (J.act B + Z ω) e' Xs‖ₑ) +
            ∑' i, ‖dirDeriv (r i) (J.act B' + Z ω) e' Xs‖ₑ := ENNReal.tsum_add
        _ ≤ Mf + Mf := add_le_add (fam_enorm_le hF hc hC hβ _ (by omega) e' Xs hXs)
            (fam_enorm_le hF hc hC hβ _ (by omega) e' Xs hXs)
        _ = 2 * Mf := by ring
  have hcol0 : ∀ g, ∑' f, ‖J f g‖ₑ ≤ Cw := by
    intro g
    have h := col_w_le hcJ hJ (κ := 0) (by linarith) g
    simp only [mul_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h
    exact h
  have hcol1 : ∑' f0, ‖J f0 e‖ₑ * Lf f0 ≤
      Cw * lipB + 2 * Mf * ENNReal.ofReal (Real.exp (-(cJ / 2 * (ρ / 4)))) * Cw := by
    have hw := col_w_le hcJ hJ (κ := cJ / 4) (by linarith) e
    have he : 2 * (cJ / 4) = cJ / 2 := by ring
    simp only [he] at hw
    calc _ ≤ ∑' f0, (‖J f0 e‖ₑ * lipB + 2 * Mf * ENNReal.ofReal (Real.exp (-(cJ / 2 * (ρ / 4)))) *
          (ENNReal.ofReal (Real.exp (cJ / 2 * pdist f0.1 (coarseZ b e.1))) * ‖J f0 e‖ₑ)) := by
          refine ENNReal.tsum_le_tsum fun f0 => ?_
          by_cases hn : (pdist f0.1 (coarseZ b e.1) : ℝ) < ρ / 4
          · simp only [hLf, if_pos hn]; exact le_self_add
          · simp only [hLf, if_neg hn]
            refine le_trans ?_ le_add_self
            have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-(cJ / 2 * (ρ / 4)))) *
                ENNReal.ofReal (Real.exp (cJ / 2 * pdist f0.1 (coarseZ b e.1))) := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              rw [← ENNReal.ofReal_one]
              refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
              push Not at hn
              nlinarith
            calc ‖J f0 e‖ₑ * (2 * Mf) = 2 * Mf * 1 * ‖J f0 e‖ₑ := by ring
              _ ≤ 2 * Mf * (ENNReal.ofReal (Real.exp (-(cJ / 2 * (ρ / 4)))) *
                  ENNReal.ofReal (Real.exp (cJ / 2 * pdist f0.1 (coarseZ b e.1)))) * ‖J f0 e‖ₑ := by
                  gcongr
              _ = _ := by ring
      _ = (∑' f0, ‖J f0 e‖ₑ) * lipB + 2 * Mf * ENNReal.ofReal (Real.exp (-(cJ / 2 * (ρ / 4)))) *
          ∑' f0, ENNReal.ofReal (Real.exp (cJ / 2 * pdist f0.1 (coarseZ b e.1))) * ‖J f0 e‖ₑ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      _ ≤ _ := by gcongr; exact hcol0 e
  have hdiff : ∀ p : ι × (Fin (j' + 1) → Link ℤ),
      ‖(∏ k, J (p.2 k) (E k)) * ∫ ω, dirDeriv (r p.1) (J.act B + Z ω) p.2 Xs ∂P -
        (∏ k, J (p.2 k) (E k)) * ∫ ω, dirDeriv (r p.1) (J.act B' + Z ω) p.2 Xs ∂P‖ₑ ≤
      (∏ k, ‖J (p.2 k) (E k)‖ₑ) * ∫⁻ ω, ‖dirDeriv (r p.1) (J.act B + Z ω) p.2 Xs -
        dirDeriv (r p.1) (J.act B' + Z ω) p.2 Xs‖ₑ ∂P := by
    intro p
    rw [← mul_sub, ← integral_sub (hI p.1 p.2) (hI' p.1 p.2), ← enorm_prod_real]
    exact enorm_gaussTerm_le P _ _
  calc _ ≤ ∑' p : ι × (Fin (j' + 1) → Link ℤ), (∏ k, ‖J (p.2 k) (E k)‖ₑ) *
          ∫⁻ ω, ‖dirDeriv (r p.1) (J.act B + Z ω) p.2 Xs -
            dirDeriv (r p.1) (J.act B' + Z ω) p.2 Xs‖ₑ ∂P :=
        (tsum_sub_enorm_le hs hs').trans (ENNReal.tsum_le_tsum hdiff)
    _ = ∑' e' : Fin (j' + 1) → Link ℤ, (∏ k, ‖J (e' k) (E k)‖ₑ) *
          ∑' i, ∫⁻ ω, ‖dirDeriv (r i) (J.act B + Z ω) e' Xs -
            dirDeriv (r i) (J.act B' + Z ω) e' Xs‖ₑ ∂P :=
        tsum_pair_rearr (fun e' => ∏ k, ‖J (e' k) (E k)‖ₑ) (fun i e' =>
          ∫⁻ ω, ‖dirDeriv (r i) (J.act B + Z ω) e' Xs - dirDeriv (r i) (J.act B' + Z ω) e' Xs‖ₑ ∂P)
    _ ≤ ∑' e' : Fin (j' + 1) → Link ℤ, (∏ k, ‖J (e' k) (E k)‖ₑ) * Lf (e' 0) := by
        refine ENNReal.tsum_le_tsum fun e' => ?_
        gcongr
        refine (tsum_lintegral_le' P _).trans ?_
        refine (lintegral_mono fun ω => hpt e' ω).trans ?_
        rw [lintegral_const, measure_univ, mul_one]
    _ = (∑' f0, ‖J f0 e‖ₑ * Lf f0) * ∏ k, ∑' f, ‖J f (es k)‖ₑ := tsum_cons_prod J e es Lf
    _ ≤ (Cw * lipB + 2 * Mf * ENNReal.ofReal (Real.exp (-(cJ / 2 * (ρ / 4)))) * Cw) * Cw ^ j' := by
        gcongr
        calc ∏ k, ∑' f, ‖J f (es k)‖ₑ ≤ ∏ _k : Fin j', Cw :=
              Finset.prod_le_prod' fun k _ => hcol0 (es k)
          _ = Cw ^ j' := by simp

end YMFlow.M2.Proofs.Comparison
