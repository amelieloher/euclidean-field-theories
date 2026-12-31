module

public import Phi44.Statements.P1.SusceptibilityAsymptotics
public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.S9.TunedTori
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.MovingStop
public import Phi44.Statements.S8a.Step
public import Phi44.Statements.S8b.Coefficients
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S9.TwoMassesAtStop
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.Foundations.S9.SumOfLevelField
public import Phi44.Statements.S9.GibbsMoments
public import Phi44.Statements.Foundations.Fnd.Fourier
public import Phi44.Statements.Foundations.S1011.FreeState
public import Phi44.Statements.Foundations.P1.Gibbs
import Phi44.Proofs.P1.Chi.Law
import Phi44.Proofs.P1.Chi.MovingLimit
import Phi44.Proofs.P1.Chi.TunedLimit
import Phi44.Proofs.P1.Chi.StopEnd
import Phi44.Proofs.P1.Chi.StopExports
import Phi44.Proofs.P1.Chi.StopFixed
import Phi44.Proofs.P1.Chi.Asymptotic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proposition 1.1, susceptibility

The derivative is integrated along the stops before the limit in depth
(paper lines 3004–3027). Positivity of the limiting mass difference then
allows the local-limit proof of the stop susceptibility. The right limit
and its small-coupling amplitude follow as in lines 3028–3035.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

private theorem chi_setup_and {P Q : TunedSetup → Prop}
    (hP : TunedSetup.Eventually P) (hQ : TunedSetup.Eventually Q) :
    TunedSetup.Eventually (fun D => P D ∧ Q D) := by
  unfold TunedSetup.Eventually at *
  filter_upwards [hP, hQ] with κ hP hQ
  filter_upwards [hP, hQ] with b hP hQ
  intro hb ho
  filter_upwards [hP hb ho, hQ hb ho] with θ hP hQ
  intro Q₀ hQ₀ hRatio
  filter_upwards [hP Q₀ hQ₀ hRatio, hQ Q₀ hQ₀ hRatio] with Cbar hP hQ
  exact hP.and hQ

private theorem chi_setup_exists {P : TunedSetup → Prop} (h : TunedSetup.Eventually P) :
    ∃ D : TunedSetup, P D ∧ D.θ ≤ 1 ∧ Even D.Q := by
  unfold TunedSetup.Eventually at h
  obtain ⟨κ, hκ⟩ := h.exists
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 hκ
  let b := 2 * b₀ + 3
  have hb : b₀ ≤ b := by dsimp [b]; omega
  have hpos : 0 < b := by dsimp [b]; omega
  have hodd : Odd b := ⟨b₀ + 1, by dsimp [b]; omega⟩
  have hθ := (hb₀ b hb) hpos hodd
  obtain ⟨θ, hθ, hθ₀⟩ := (hθ.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨q, hq⟩ := exists_nat_ge ((b : ℝ) ^ 2 / θ)
  let Q := 2 * (q + 1)
  have hQ : 0 < Q := by dsimp [Q]; omega
  have hQq : (q : ℝ) ≤ Q := by exact_mod_cast (show q ≤ Q by dsimp [Q]; omega)
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hratio : IsDepthRatio b θ Q :=
    ⟨hθ₀.1, hQ, ⟨q + 1, by dsimp [Q]; omega⟩, hq.trans (hQq.trans (by nlinarith))⟩
  obtain ⟨Cbar, hCbar⟩ := (hθ Q hQ hratio).exists
  obtain ⟨K', hK'⟩ := hCbar.exists
  exact ⟨⟨κ, b, θ, Q, Cbar, K', hpos, hQ⟩, hK', hθ₀.2, hratio.2.2.1⟩

private theorem chi_prefactor_eq {D : TunedSetup} {g c C E : ℝ}
    (R : ChiRegularStops D g c C E) {Z : ℝ} :
    (9 * Real.log (D.b : ℝ) / (8 * Real.pi ^ 2)) ^ (1 / 3 : ℝ) / Z /
        |Real.log (chi_scale_ratio D)| ^ (1 / 3 : ℝ) =
      (9 / (16 * Real.pi ^ 2)) ^ (1 / 3 : ℝ) / Z := by
  have hb : (1 : ℝ) < D.b := by exact_mod_cast (show 1 < D.b from lt_of_lt_of_le (by decide) R.three_le_b)
  have hlog := Real.log_pos hb
  have hq : |Real.log (chi_scale_ratio D)| = 2 * Real.log D.b := by
    rw [chi_scale_ratio, Real.log_inv, Real.log_pow, abs_neg, abs_of_nonneg (by positivity)]
    norm_num
  rw [hq, div_div, mul_comm Z, ← div_div, ← Real.div_rpow (by positivity) (by positivity)]
  have he : (9 * Real.log (D.b : ℝ) / (8 * Real.pi ^ 2)) / (2 * Real.log D.b) =
      9 / (16 * Real.pi ^ 2) := by
    field_simp [Real.pi_ne_zero, hlog.ne']
    ring
  rw [he]

/-- Proposition 1.1 from the critical-point, stopped-flow and Gibbs
statements. -/
public theorem susceptibilityAsymptotics_of (h1 : Phi44.CriticalPoint.Stmt)
    (h2 : Phi44.TunedTori.Stmt) (_h3 : Phi44.CriticalFlow.Stmt) (h4 : Phi44.TunedMass.Stmt)
    (_h5 : Phi44.TunedFlowExists.Stmt) (h6 : Phi44.MovingStop.Stmt) (h7 : Phi44.FixedLevelFlow.Stmt)
    (_h8 : Phi44.TwoMassesAtStop.Stmt) (h9 : Phi44.OneStep.Stmt) (h10 : Phi44.FlowCoefficients.Stmt)
    (h11 : Phi44.FlowExports.Stmt) (_h12 : Phi44.GaussianReference.Stmt) (h13 : Phi44.GaussianReference.alias.Stmt)
    (_h14 : Phi44.SumOfLevelField.Stmt) (h15 : Phi44.GibbsMoments.Stmt) (_h16 : Phi44.RiemannSum.Stmt)
    (h17 : Phi44.FreeStateLaw.Stmt) (h18 : Phi44.FreeStateCorrelationsNonnegative.ofLimit.Stmt)
    (h19 : Phi44.FreeStateIsTemperedGibbs.Stmt) (h20 : Phi44.SusceptibilityAntitone.Stmt) :
    Phi44.SusceptibilityAsymptotics.Stmt := by
  have hs := chi_stop_maps_of h4 h9 h10 h6
  have hf := chi_fixed_level_of h7
  have hX := chi_stop_exports_of h11
  obtain ⟨D, hP, hθ₁, hQ⟩ := chi_setup_exists (chi_setup_and hs (chi_setup_and hf (chi_setup_and hX h2)))
  obtain ⟨⟨c, hc, C, hC, E, hE, hR⟩, hFix, ⟨F, hF, hExp⟩, hTori⟩ := hP
  obtain ⟨gLaw, hgLaw, hLaw⟩ := chi_law_of h1 h17 h18
  obtain ⟨gCrit, hgCrit, _, _, _, _, hCrit⟩ := h1
  let B := max C (4 * E * C)
  have hB : 0 < B := hC.trans_le (le_max_left _ _)
  let η := min gLaw (min gCrit (1 / (4 * B)))
  have hη : 0 < η := lt_min hgLaw (lt_min hgCrit (by positivity))
  obtain ⟨δ, hδ, hδin⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hR.and (hFix.and (hExp.and (hTori.and (Ioc_mem_nhdsGT hη)))))
  let g₀ := δ / 2
  refine ⟨g₀, half_pos hδ, 13 / 2 * B, by positivity, ?_⟩
  intro g hg hsmall
  have hgδ : g < δ := hsmall.trans_lt (half_lt_self hδ)
  obtain ⟨⟨R⟩, hfixed, hexport, htorus, hgη⟩ := hδin ⟨hg, hgδ⟩
  have hbg : B * g ≤ 1 / 4 := by
    have hh := hgη.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hp := (le_div_iff₀ (by positivity : 0 < 4 * B)).mp hh
    nlinarith only [hp]
  have hCg : C * g ≤ 1 / 4 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hg.le).trans hbg
  have hECg : E * C * g ≤ 1 / 2 := by
    have hh := (mul_le_mul_of_nonneg_right (le_max_right C (4 * E * C)) hg.le).trans hbg
    nlinarith only [hh]
  obtain ⟨hlaw, hfinite⟩ := hLaw g hg ((show g ≤ η from hgη.2).trans (min_le_left _ _))
  have huniq := (hCrit g hg ((show g ≤ η from hgη.2).trans ((min_le_right _ _).trans (min_le_left _ _)))).2.2.2.2.1
  refine ⟨hlaw, ?_⟩
  let a := (1 / 6 : ℝ) / (C * g) ^ (1 / 3 : ℝ)
  let U := (9 / 2 : ℝ) / (c * g) ^ (1 / 3 : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨K, hK, hz⟩ := chi_z_bounds_eventually R hg hc hC hE hCg hECg
  obtain ⟨σ, Z, gc₀, Λ, hσ, hΛ, hZ, hgc₀⟩ := chi_extract_depth R hg hc hC hE hK ha hU hz
  obtain ⟨Zinf, hZinfA, hZlim, hgc₀pos, hcoupling, h_initial, hratio⟩ :=
    chi_tuned_derivative_limit R hg hc hC hE hECg ha hz hσ hZ hgc₀
  have hZinf := ha.trans_le hZinfA
  have hFixed : R.HasFixedComparison := by
    intro i
    obtain ⟨ϖ, hϖ, hcmp⟩ := hfixed i
    exact ⟨ϖ, hϖ, fun M s s' hi hi' => hcmp M s s' hi hi' (R.coords M s) (R.coords M s')⟩
  have hExport : R.HasExports F := fun M s => hexport M s (R.coords M s)
  let q := chi_scale_ratio D
  let β := 9 * Real.log (D.b : ℝ) / (8 * Real.pi ^ 2)
  let A := β ^ (1 / 3 : ℝ) / Zinf
  have hb : (1 : ℝ) < D.b := by exact_mod_cast (show 1 < D.b from lt_of_lt_of_le (by decide) R.three_le_b)
  have hA : 0 < A := div_pos (Real.rpow_pos_of_pos
    (div_pos (mul_pos (by norm_num) (Real.log_pos hb)) (by positivity)) _) hZinf
  let M (j : ℕ) := σ j + 1
  have hM : Tendsto M atTop atTop := (tendsto_add_atTop_nat 1).comp hσ.tendsto_atTop
  have hI : chi_last_masses D = Set.Icc (q * D.θ) D.θ := chi_last_masses_eq D
  have hTunefull : Tendsto (fun m => R.mass m m D.θ) atTop (𝓝 (criticalMass g)) :=
    (htorus _ (fun m hm => chi_tuned_mass_is_tuned R.coords R.three_le_b R.odd_b R.theta_pos hm)).1
  have hTune := hTunefull.comp hM
  have hD := chi_moving_derivative_uniform R hFixed hg hc hC hE ha hU hz hσ hZinf hZlim hZ
  have hJ := chi_stop_jump_uniform R hg
  let P (d j : ℕ) (x : ℝ) := if K ≤ j then R.mass (M d) j x else 0
  let L (n : ℕ) (x : ℝ) := if K ≤ n then Λ n x else 0
  have hPL (n : ℕ) (_hn : 1 ≤ n) (x : ℝ) (hx : x ∈ Set.Icc (q * D.θ) D.θ) :
      Tendsto (fun d => P d n x) atTop (𝓝 (L n x)) := by
    by_cases h : K ≤ n
    · simpa only [P, L, ite_eq_left h] using (hΛ n h).2 x (hI.symm ▸ hx)
    · simpa only [P, L, ite_eq_right h] using
        (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hPC (d j : ℕ) (hj : 1 ≤ j) (hMd : j ≤ M d) :
      ContDiffOn ℝ 1 (P d j) (Set.Icc (q * D.θ) D.θ) := by
    rw [← hI]
    by_cases h : K ≤ j
    · simp only [P, ite_eq_left h]
      exact R.regular (M d) j hj hMd
    · simpa only [P, ite_eq_right h] using
        (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => (0 : ℝ)) (chi_last_masses D))
  have hPT : Tendsto (fun d => P d (M d) D.θ) atTop (𝓝 (criticalMass g)) := by
    refine hTune.congr' ?_
    filter_upwards [tendsto_atTop.1 hM K] with d hd
    exact (ite_eq_left hd).symm
  have hMass := chi_rescaled_stop_mass_limit (chi_scale_ratio_pos D) R.q_lt_one R.theta_pos hA
    (F := P) (Λ := L) hM hPC hPL hPT
  have hDer : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ d in atTop, ∀ j ∈ Finset.Icc n (M d),
      ∀ x ∈ Set.Icc (q * D.θ) D.θ,
        |derivWithin (P d j) (Set.Icc (q * D.θ) D.θ) x - A * chi_stop_scale q j| ≤ ε * chi_stop_scale q j := by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hD ε hε)
    filter_upwards [eventually_ge_atTop (max N K)] with n hn
    refine Eventually.of_forall fun d j hj x hx => ?_
    obtain ⟨hnj, hjM⟩ := Finset.mem_Icc.mp hj
    have hjK := ((le_max_right N K).trans hn).trans hnj
    have hjN := ((le_max_left N K).trans hn).trans hnj
    have hpos : 0 < chi_stop_scale q j :=
      mul_pos (pow_pos (chi_scale_ratio_pos D) _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hK.trans hjK)) _)
    have hh := hN j hjN d hjM (hK.trans hjK) x (hI.symm ▸ hx)
    change |derivWithin (R.mass (M d) j) (chi_last_masses D) x / chi_stop_scale q j - A| < ε at hh
    rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_lt_iff₀ hpos, mul_comm (chi_stop_scale q j) A] at hh
    simpa only [P, ite_eq_left hjK, hI] using hh.le
  have hGap : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ d in atTop, ∀ j ∈ Finset.Ico n (M d),
      |P d j (q * D.θ) - P d (j + 1) D.θ| ≤ ε * chi_stop_scale q j := by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hJ ε hε)
    filter_upwards [eventually_ge_atTop (max N K)] with n hn
    refine Eventually.of_forall fun d j hj => ?_
    obtain ⟨hnj, hjM⟩ := Finset.mem_Ico.mp hj
    have hjK := ((le_max_right N K).trans hn).trans hnj
    have hjN := ((le_max_left N K).trans hn).trans hnj
    let s := R.atStop (M d) j (hK.trans hjK) hjM.le D.θ R.last_mem
    have hqθ : q * D.θ = D.θ / (D.b : ℝ) ^ 2 := by rw [div_eq_mul_inv, mul_comm]; rfl
    simpa only [P, ite_eq_left hjK, ite_eq_left (hjK.trans (Nat.le_succ j)), hqθ] using
      hN j hjN (M d) s rfl hjM
  have hMass' (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (q * D.θ) D.θ,
        |(Λ n t - criticalMass g) / chi_stop_scale q n - A * t| < ε := by
    filter_upwards [hMass hDer hGap ε hε, eventually_ge_atTop K] with n hn hnK t ht
    simpa only [L, ite_eq_left hnK] using hn t ht
  have hpos : ∀ᶠ n in atTop, ∀ t ∈ chi_last_masses D, criticalMass g < Λ n t := by
    have hlo := mul_pos (chi_scale_ratio_pos D) R.theta_pos
    filter_upwards [hMass' (A * (q * D.θ) / 2) (by positivity), eventually_gt_atTop (0 : ℕ)]
      with n hFn hn t ht
    have ht' : t ∈ Set.Icc (q * D.θ) D.θ := hI ▸ ht
    have hh := (abs_lt.mp (hFn t ht')).1
    have hs := mul_le_mul_of_nonneg_left ht'.1 hA.le
    have hp : 0 < (Λ n t - criticalMass g) / chi_stop_scale q n := by
      linarith only [hh, hs, mul_pos hA hlo]
    have hscale : 0 < chi_stop_scale q n :=
      mul_pos (pow_pos (chi_scale_ratio_pos D) _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    exact sub_pos.mp ((div_pos_iff.mp hp).resolve_right (fun h => hscale.not_gt h.2)).1
  have hChi := chi_stop_chi_uniform R h13 h15 h19 hg hc hC hQ hθ₁ hlaw huniq hF hExport hσ hK
    (fun n hn t ht => (hΛ n hn).2 t ht) hpos
  have hCont : ∀ᶠ n in atTop, ContinuousOn (Λ n) (Set.Icc (q * D.θ) D.θ) :=
    (eventually_ge_atTop K).mono fun n hn => hI ▸ (hΛ n hn).1
  have hlim := chi_limit_from_stops hg (chi_scale_ratio_pos D) R.q_lt_one R.theta_pos hA hlaw h20
    hCont hMass' (fun ε hε => (hChi ε hε).mono fun n hn t ht => hn t (hI.symm ▸ ht))
  let cg := (9 / (16 * Real.pi ^ 2)) ^ (1 / 3 : ℝ) / Zinf
  have hgPow := Real.rpow_pos_of_pos hgc₀pos (1 / 3 : ℝ)
  let z₀ := Z 0 * gc₀ ^ (1 / 3 : ℝ)
  have heq : z₀ / gc₀ ^ (1 / 3 : ℝ) = Z 0 := mul_div_cancel_right₀ _ hgPow.ne'
  have hZ0 : 0 ≤ Z 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (hZ 0)
    filter_upwards [tendsto_atTop.1 hM K] with j hj
    exact ha.le.trans ((hz (M j) (R.atLast (M j) (Nat.succ_pos _)) hj 0 (Nat.zero_le _)).1)
  have hratio' : |Zinf - z₀ / gc₀ ^ (1 / 3 : ℝ)| ≤ B * g * (z₀ / gc₀ ^ (1 / 3 : ℝ)) := by
    rw [heq]
    exact hratio.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hg.le) hZ0)
  refine ⟨cg, chi_amplitude_error hg hgc₀pos hB.le hbg
    (hcoupling.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    (h_initial.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg.le)) hratio', hfinite, ?_⟩
  have hecg : A / |Real.log q| ^ (1 / 3 : ℝ) = cg := chi_prefactor_eq R
  rwa [← hecg]

end Phi44.Proofs
