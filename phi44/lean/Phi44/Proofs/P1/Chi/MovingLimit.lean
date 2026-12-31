module

public import Phi44.Proofs.P1.Chi.StopScale
import Phi44.Proofs.P1.Chi.StopBounds
import Phi44.Proofs.P1.Chi.StopFixed
import Phi44.Proofs.P1.Chi.DerivativeLimit
import Phi44.Proofs.P1.Chi.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform convergence of the moving mass derivative

The fixed-level comparison transfers the limiting tuned derivative to every
moving stop. The tangent ratio controls the later levels, and the inverse
coupling slope supplies the cube root in paper line 3008.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

variable {D : TunedSetup} {g c C E : ℝ} (R : ChiRegularStops D g c C E)

/-- The fixed-level moduli applied to the coordinates of the chosen stops. -/
@[expose] public def ChiRegularStops.HasFixedComparison : Prop :=
  ∀ i : ℕ, ∃ ϖ : ℝ → ℝ, Tendsto ϖ (𝓝[≥] 0) (𝓝 0) ∧
    ∀ (M : ℕ) (s s' : Stop D.b D.θ M), i ≤ s.n → i ≤ s'.n →
      let U := R.coords M s
      let V := R.coords M s'
      |U.coupling i U.mass - V.coupling i V.mass| +
        |zCoord D.b i (U.stiffness i) (U.remainder i) U.mass -
          zCoord D.b i (V.stiffness i) (V.remainder i) V.mass| ≤
          ϖ (|U.mass - V.mass| + |s.sched i - s'.sched i|)

private theorem chi_normalized_fixed_compare {σ : ℕ → ℕ} (hFixed : R.HasFixedComparison)
    (hg : 0 < g) (hc : 0 < c)
    {K : ℕ} {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hz : ∀ M (s : Stop D.b D.θ M), K ≤ s.n → ∀ i ≤ s.n,
      a ≤ (R.coords M s).normalizedDerivative i ∧ (R.coords M s).normalizedDerivative i ≤ B)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (s : ∀ j, Stop D.b D.θ (σ (d j) + 1)) (hStop : Tendsto (fun j => (s j).n) atTop atTop)
    {Z : ℕ → ℝ}
    (hZ : ∀ i, Tendsto (fun j => (R.coords (σ j + 1) (R.atLast (σ j + 1) (Nat.succ_pos _))).normalizedDerivative i)
      atTop (𝓝 (Z i))) (i : ℕ) :
    Tendsto (fun j => (R.coords (σ (d j) + 1) (s j)).normalizedDerivative i) atTop (𝓝 (Z i)) := by
  let M j := σ (d j) + 1
  let V (j : ℕ) := R.coords (M j) (R.atLast (M j) (Nat.succ_pos _))
  let U (j : ℕ) := R.coords (M j) (s j)
  let t (j : ℕ) := R.atLast (M j) (Nat.succ_pos _)
  have hM : Tendsto M atTop atTop := by
    refine tendsto_atTop_mono (fun j => (s j).n_le) hStop
  have h0 := (hZ i).comp hd
  obtain ⟨ϖ, hϖ, hfix⟩ := hFixed i
  have hdMass : Tendsto (fun j => |(U j).mass - (V j).mass|) atTop (𝓝 0) := by
    have hh := ((chi_mass_error_tendsto (chi_scale_ratio_pos D).le R.q_lt_one hg).comp hStop).const_mul E
    rw [mul_zero] at hh
    refine tendsto_const_nhds.squeeze hh (fun _ => abs_nonneg _) (fun j => ?_)
    have hEq : R.mass (M j) (M j) D.θ = (V j).mass := R.mass_eq (M j) (t j)
    have hB := R.mass_difference (M j) (s j)
    change |(U j).mass - R.mass (M j) (M j) D.θ| ≤ _ at hB
    rw [hEq, ← chi_scale_ratio_pow] at hB
    exact hB.trans_eq (by simp only [Function.comp_apply, mul_assoc])
  have hds := chi_stop_sched_tendsto R.three_le_b s hStop i
  have hdt := chi_stop_sched_tendsto R.three_le_b t hM i
  have harg := hdMass.add ((hds.sub hdt).abs)
  rw [sub_self, abs_zero, add_zero] at harg
  have hi : ∀ᶠ j in atTop, max K i ≤ (s j).n := tendsto_atTop.1 hStop (max K i)
  let u (j : ℕ) := (U j).coupling i (U j).mass
  let v (j : ℕ) := (V j).coupling i (V j).mass
  let p (j : ℕ) := zCoord D.b i ((U j).stiffness i) ((U j).remainder i) (U j).mass
  let r (j : ℕ) := zCoord D.b i ((V j).stiffness i) ((V j).remainder i) (V j).mass
  have hraw : ∀ᶠ j in atTop,
      |u j - v j| + |p j - r j| ≤ ϖ (|(U j).mass - (V j).mass| + |(s j).sched i - (t j).sched i|) := by
    filter_upwards [hi] with j hj
    have hj' := (le_max_right K i).trans hj
    exact hfix (M j) (s j) (t j) hj' (hj'.trans (s j).n_le)
  have hRawLim := hϖ.comp (tendsto_nhdsWithin_iff.mpr ⟨harg,
    Eventually.of_forall fun j => add_nonneg (abs_nonneg _) (abs_nonneg _)⟩)
  have hdist : Tendsto (fun j => dist (p j, u j) (r j, v j)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hRawLim (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hraw] with j hj
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact (max_le (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))).trans hj
  let lo := c / (g⁻¹ + i)
  let up := C / (g⁻¹ + i)
  let B' := B * up ^ (1 / 3 : ℝ)
  let I := Set.Icc 0 B' ×ˢ Set.Icc lo up
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hI : IsCompact I := isCompact_Icc.prod isCompact_Icc
  let N (z : ℝ × ℝ) := z.1 / z.2 ^ (1 / 3 : ℝ)
  have hN : ContinuousOn N I := continuous_fst.continuousOn.div
    (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).comp continuous_snd).continuousOn)
    (fun z hz => (Real.rpow_pos_of_pos (hlo.trans_le hz.2.1) _).ne')
  have memI (j : ℕ) {w : Stop D.b D.θ (M j)}
      (hKw : K ≤ w.n) (hiw : i ≤ w.n) :
      let T := R.coords (M j) w
      (zCoord D.b i (T.stiffness i) (T.remainder i) T.mass, T.coupling i T.mass) ∈ I := by
    dsimp only [I]
    let T := R.coords (M j) w
    have hpw := T.coupling_pos hg hc hiw
    have hpos := Real.rpow_pos_of_pos hpw (1 / 3 : ℝ)
    have hZb := hz (M j) w hKw i hiw
    have hh : zCoord D.b i (T.stiffness i) (T.remainder i) T.mass =
        T.normalizedDerivative i * T.coupling i T.mass ^ (1 / 3 : ℝ) := by
      unfold ChiStopCoordinates.normalizedDerivative
      rw [div_mul_cancel₀ _ hpos.ne']
    have hPow := Real.rpow_le_rpow hpw.le (T.bounds i hiw).2.1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    refine ⟨⟨?_, ?_⟩, (T.bounds i hiw).1, (T.bounds i hiw).2.1⟩
    · change 0 ≤ zCoord D.b i (T.stiffness i) (T.remainder i) T.mass
      rw [hh]
      exact mul_nonneg (ha.le.trans hZb.1) hpos.le
    · change zCoord D.b i (T.stiffness i) (T.remainder i) T.mass ≤ B'
      rw [hh]
      exact mul_le_mul hZb.2 hPow hpos.le hB
  have hIU : ∀ᶠ j in atTop, (p j, u j) ∈ I := hi.mono fun j hj =>
    memI j ((le_max_left _ _).trans hj) ((le_max_right _ _).trans hj)
  have hIV : ∀ᶠ j in atTop, (r j, v j) ∈ I := hi.mono fun j hj =>
    memI j ((le_max_left _ _).trans hj |>.trans (s j).n_le)
      ((le_max_right _ _).trans hj |>.trans (s j).n_le)
  have hh := chi_tendsto_sub_zero_of_uniform_continuousOn (hI.uniformContinuousOn_of_continuous hN)
    hIU hIV hdist
  have hFinal := hh.add h0
  rw [zero_add] at hFinal
  exact hFinal.congr fun j => sub_add_cancel _ _

/-- Uniform asymptotic derivative estimate, along the common depth
subsequence, for every stop at sufficiently large level. -/
public theorem chi_moving_derivative_uniform (hFixed : R.HasFixedComparison)
    (hg : 0 < g) (hc : 0 < c) (hC : 0 < C) (hE : 0 < E)
    {K : ℕ} {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hz : ∀ M (s : Stop D.b D.θ M), K ≤ s.n → ∀ i ≤ s.n,
      a ≤ (R.coords M s).normalizedDerivative i ∧ (R.coords M s).normalizedDerivative i ≤ B)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {Z : ℕ → ℝ} {Zinf : ℝ} (hZinf : 0 < Zinf) (hZlim : Tendsto Z atTop (𝓝 Zinf))
    (hZ : ∀ i, Tendsto (fun j => (R.coords (σ j + 1) (R.atLast (σ j + 1) (Nat.succ_pos _))).normalizedDerivative i)
      atTop (𝓝 (Z i))) :
    let β := 9 * Real.log (D.b : ℝ) / (8 * Real.pi ^ 2)
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ j : ℕ, n ≤ σ j + 1 → 1 ≤ n → ∀ x ∈ chi_last_masses D,
      |derivWithin (R.mass (σ j + 1) n) (chi_last_masses D) x / chi_stop_scale (chi_scale_ratio D) n -
        β ^ (1 / 3 : ℝ) / Zinf| < ε := by
  let β := 9 * Real.log (D.b : ℝ) / (8 * Real.pi ^ 2)
  have hb : (1 : ℝ) < D.b := by exact_mod_cast (show 1 < D.b from lt_of_lt_of_le (by decide) R.three_le_b)
  have hβ : 0 < β := div_pos (mul_pos (by norm_num) (Real.log_pos hb)) (by positivity)
  have hUnif := chi_uniform_of_sequences
    (fun n (p : ℕ × ℝ) => n ≤ σ p.1 + 1 ∧ 1 ≤ n ∧ p.2 ∈ chi_last_masses D)
    (fun n p => derivWithin (R.mass (σ p.1 + 1) n) (chi_last_masses D) p.2 /
      chi_stop_scale (chi_scale_ratio D) n) (β ^ (1 / 3 : ℝ) / Zinf) ?_
  · dsimp only
    intro ε hε
    filter_upwards [hUnif ε hε] with n hn j hj hpos x hx
    exact hn (j, x) ⟨hj, hpos, hx⟩
  · intro n p hn hp
    let d (j : ℕ) := (p j).1
    let M (j : ℕ) := σ (d j) + 1
    have hd : Tendsto d atTop atTop := by
      apply tendsto_atTop.2
      intro k
      filter_upwards [tendsto_atTop.1 hn (σ k + 1)] with j hj
      change k ≤ (p j).1
      by_contra! h
      have hbad := Nat.add_lt_add_right (hσ h) 1
      exact hbad.not_ge (hj.trans (hp j).1)
    let s (j : ℕ) := R.atStop (M j) (n j) (hp j).2.1 (hp j).1 (p j).2 (hp j).2.2
    let T (j : ℕ) := R.coords (M j) (s j)
    let w (i j : ℕ) := (T j).normalizedDerivative i
    let z (j : ℕ) := w (n j) j
    let x (j : ℕ) := (T j).coupling (n j) (T j).mass
    let e (i : ℕ) := E * C * B / (g⁻¹ + (i : ℝ))
    have hRate : Tendsto (fun j => g⁻¹ + (n j : ℝ)) atTop atTop :=
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).comp hn
    have he : Tendsto e atTop (𝓝 0) := by
      have hlim : Tendsto (fun i : ℕ => g⁻¹ + (i : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
      have hh := hlim.inv_tendsto_atTop.const_mul (E * C * B)
      rw [mul_zero] at hh
      exact hh
    have hw (i : ℕ) : Tendsto (w i) atTop (𝓝 (Z i)) :=
      chi_normalized_fixed_compare R hFixed hg hc ha hB hz hd s hn hZ i
    have hzw (i : ℕ) : ∀ᶠ j in atTop, |z j - w i j| ≤ e i := by
      filter_upwards [tendsto_atTop.1 hn (max i K)] with j hj
      have hijn := (le_max_left i K).trans hj
      have hZb := hz (M j) (s j) ((le_max_right i K).trans hj) i hijn
      have hwp := ha.trans_le hZb.1
      have hTan := R.ratio (M j) (s j) i hijn
      change |z j / w i j - 1| ≤ _ at hTan
      rw [div_sub_one hwp.ne', abs_div, abs_of_pos hwp, div_le_iff₀ hwp] at hTan
      refine hTan.trans ?_
      calc
        _ ≤ E * (C / (g⁻¹ + i)) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left ((T j).bounds i hijn).2.1 hE.le) hZb.2 hwp.le (by positivity)
        _ = e i := by dsimp only [e]; ring
    have hzlim := chi_moving_z_tendsto hZlim he hw hzw
    have hx (j : ℕ) : 0 < x j := (T j).coupling_pos hg hc (show n j ≤ (s j).n from le_rfl)
    have hRun : Tendsto (fun j => (x j)⁻¹ / (n j : ℝ)) atTop (𝓝 β) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hn.eventually (chi_stop_running_uniform R hg hc hC ε hε)] with j hj
      rw [Real.dist_eq]
      exact hj (M j) (s j) rfl
    let Zraw (j : ℕ) := zCoord D.b (n j) ((T j).stiffness (n j)) ((T j).remainder (n j)) (T j).mass
    let P (j : ℕ) := derivWithin (R.mass (M j) (n j)) (chi_last_masses D) (p j).2 *
      ((D.ell (n j)) ^ 2 * Zraw j)
    have hP : Tendsto P atTop (𝓝 1) := by
      have hh := hRate.inv_tendsto_atTop.const_mul (E * C)
      rw [mul_zero] at hh
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hh.eventually_lt_const hε] with j hj
      rw [Real.dist_eq]
      refine (R.tangent (M j) (s j)).trans_lt ?_
      have hbound := mul_le_mul_of_nonneg_left ((T j).bounds (n j) le_rfl).2.1 hE.le
      exact hbound.trans_lt ((by
        change E * C * (g⁻¹ + (n j : ℝ))⁻¹ < ε at hj
        simpa only [div_eq_mul_inv, mul_assoc] using hj))
    have hD := chi_derivative_factor_limit hβ hZinf
      (Eventually.of_forall fun j => Nat.cast_pos.mpr (hp j).2.1) (Eventually.of_forall hx) hRun hzlim hP
    refine hD.congr' ?_
    filter_upwards [tendsto_atTop.1 hn K] with j hj
    have hnj : (0 : ℝ) < n j := Nat.cast_pos.mpr (hp j).2.1
    have hzp : 0 < z j := ha.trans_le (hz (M j) (s j) hj (n j) le_rfl).1
    have hxp := Real.rpow_pos_of_pos (hx j) (1 / 3 : ℝ)
    have heq : Zraw j = z j * x j ^ (1 / 3 : ℝ) := by
      change Zraw j = (Zraw j / x j ^ (1 / 3 : ℝ)) * x j ^ (1 / 3 : ℝ)
      exact (div_mul_cancel₀ _ hxp.ne').symm
    have hpos : (0 : ℝ) < (D.ell (n j)) ^ 2 := by
      have hb₀ : (0 : ℝ) < D.b := zero_lt_one.trans hb
      unfold TunedSetup.ell
      positivity
    change P j / (z j * (x j * (n j : ℝ)) ^ (1 / 3 : ℝ)) = _
    dsimp only [P]
    rw [chi_stop_scale, chi_scale_ratio_pow, Real.mul_rpow (hx j).le hnj.le, heq]
    field_simp [hzp.ne', hxp.ne', (Real.rpow_pos_of_pos hnj (1 / 3 : ℝ)).ne', hpos.ne']
    exact mul_comm _ _

end Phi44.Proofs
