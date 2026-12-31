module

public import Phi44.Proofs.S9.Crit.Setup
public import Phi44.Proofs.S9.Crit.Phase
import Mathlib.Analysis.SpecificLimits.Normed

/-! The tuned-mass limit and the off-critical phases (paper lines 2875–2888). -/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

/-- Sides of depth tori diverge as the depth grows. -/
public theorem critical_side_tendsto (D : TunedSetup) (hb : 3 ≤ D.b) :
    Tendsto D.side atTop atTop := by
  have hb' : (1 : ℝ) < (D.b : ℝ) := by exact_mod_cast (show 1 < D.b by omega)
  have hQ : 0 < (D.Q : ℝ) := by exact_mod_cast D.Q_pos
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hb').const_mul_atTop hQ
  apply (tendsto_natCast_atTop_iff (R := ℝ)).1
  simpa only [Function.comp_def, TunedSetup.side, levelSide, Nat.sub_zero, Nat.cast_mul, Nat.cast_pow] using ht

private theorem scale_inverse_tendsto (D : TunedSetup) (hb : 3 ≤ D.b) :
    Tendsto (fun n => (D.ell n ^ 2)⁻¹) atTop (𝓝 0) := by
  have hb' : (1 : ℝ) < (D.b : ℝ) := by exact_mod_cast (show 1 < D.b by omega)
  exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_pow_atTop_atTop_of_one_lt hb')).inv_tendsto_atTop

private theorem scale_window_tendsto (D : TunedSetup) (hb : 3 ≤ D.b) {g : ℝ} (hg : 0 < g) :
    Tendsto (fun n : ℕ => (D.ell n ^ 2)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
  have hb' : (1 : ℝ) < (D.b : ℝ) := by exact_mod_cast (show 1 < D.b by omega)
  have hpoly : Tendsto (fun n : ℕ => (1 + g * (n : ℝ)) / (D.b : ℝ) ^ n) atTop (𝓝 0) := by
    have hc := (tendsto_pow_atTop_atTop_of_one_lt hb').inv_tendsto_atTop
    have hn := tendsto_pow_const_div_const_pow_of_one_lt 1 hb'
    refine (show Tendsto (fun n : ℕ => ((D.b : ℝ) ^ n)⁻¹ + g * ((n : ℝ) / (D.b : ℝ) ^ n))
      atTop (𝓝 0) by simpa only [zero_add, mul_zero, pow_one, Pi.inv_apply] using hc.add (hn.const_mul g)).congr ?_
    intro n
    rw [add_div, one_div, mul_div_assoc]
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hpoly
  have hbase : 1 ≤ 1 + g * (n : ℝ) := le_add_of_nonneg_right (by positivity)
  have hrpow : (1 + g * (n : ℝ)) ^ (1 / 3 : ℝ) ≤ 1 + g * (n : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase
      (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have hell : 1 ≤ D.ell n := one_le_pow₀ hb'.le
  have hdenom : D.ell n ≤ D.ell n ^ 2 := by nlinarith
  exact (mul_le_mul (inv_anti₀ (lt_of_lt_of_le zero_lt_one hell) hdenom) hrpow
    (by positivity) (by positivity)).trans_eq (by rw [div_eq_mul_inv, mul_comm]; rfl)

private theorem scale_below_tendsto (D : TunedSetup) (hb : 3 ≤ D.b) {g : ℝ} (hg : 0 < g)
    {E A : ℝ} (hE : 0 ≤ E) (hA : 0 ≤ A) :
    Tendsto (fun n : ℕ => E * A * (D.ell n ^ 2)⁻¹ * (g⁻¹ + n)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun n => by positivity) (fun n => ?_)
    (show Tendsto (fun n : ℕ => (E * A * g) * ((D.ell n ^ 2)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ)))
      atTop (𝓝 0) by simpa only [mul_zero] using (scale_window_tendsto D hb hg).const_mul (E * A * g))
  have hi : (g⁻¹ + (n : ℝ))⁻¹ ≤ g := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hg) (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) n))
  calc
    _ ≤ E * A * (D.ell n ^ 2)⁻¹ * g * (1 + g * n) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) (by positivity)
    _ = _ := by ring

/-- The limit of the tuned masses has the bare mass expansion and separates the two
phases. For a fixed mass above the limit, the torus susceptibility is eventually bounded. -/
public theorem critical_tuned_phase
    (hd : DataGibbsIsProbability.Stmt) (hGKS : GriffithsGinibre.Stmt)
    (hext : ExtremalMeasures.Stmt) (hp : PressureLimit.Stmt)
    (D : TunedSetup) (hb : 3 ≤ D.b) {g A B C E c : ℝ}
    (hg : 0 < g) (hA : 1 ≤ A) (hC : 0 < C) (hE : 0 < E) (hc : 0 < c)
    {mass : ℕ → ℝ}
    (hmass : ∀ M ≥ 1, |mass M - -(3 * g * latticeGreen 0)| ≤ C * (g ^ 2 + (D.ell M ^ 2)⁻¹))
    (hstops : ∀ n ≥ 1, ∃ M₀ : ℕ, ∀ M ≥ n, ∃ plus minus : ℝ,
      |plus - mass M| ≤ C * (D.ell n ^ 2)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ) ∧
      0 < mass M - minus ∧
      mass M - minus ≤ E * A * (D.ell n ^ 2)⁻¹ * (g⁻¹ + n)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ) ∧
      (∑ x, ∫ φ, φ 0 * φ x ∂torusGibbs (D.side M) plus g ≤ B * D.ell n ^ 2) ∧
      (∀ h ≥ 0, torusPressure (D.side M) plus g h - torusPressure (D.side M) plus g 0 ≤
        B * D.ell n ^ 2 * h ^ 2) ∧
      (M₀ ≤ M → ∀ h ≥ 0,
        c * (D.ell n)⁻¹ * (g⁻¹ + n) ^ (-(1 / 2 : ℝ)) * h - Real.log 2 / (D.side M : ℝ) ^ 4 ≤
          torusPressure (D.side M) minus g h - torusPressure (D.side M) minus g 0)) :
    ∃ a : ℝ, Tendsto mass atTop (𝓝 a) ∧
      |a - -(3 * g * latticeGreen 0)| ≤ C * g ^ 2 ∧
      (∀ m : ℝ, a < m → ∃! γ, IsTemperedGibbs g m 0 γ) ∧
      (∀ m : ℝ, m < a →
        (∃ γ, IsLargestTemperedGibbs g m γ) ∧
        ∀ γ, IsLargestTemperedGibbs g m γ → 0 < ∫ φ, φ 0 ∂γ) ∧
      ∀ m : ℝ, a < m → ∃ n ≥ 1, ∀ᶠ M in atTop,
        ∑ x, ∫ φ, φ 0 * φ x ∂torusGibbs (D.side M) m g ≤ B * D.ell n ^ 2 := by
  let center := -(3 * g * latticeGreen 0)
  let K := C * (g ^ 2 + 1)
  have hbounded : ∀ᶠ M in atTop, mass M ∈ Icc (center - K) (center + K) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), (scale_inverse_tendsto D hb).eventually
      (gt_mem_nhds zero_lt_one)] with M hM hsmall
    have h : |mass M - center| ≤ K :=
      (hmass M hM).trans (mul_le_mul_of_nonneg_left (add_le_add_right hsmall.le (g ^ 2)) hC.le)
    exact ⟨by linarith only [(abs_le.mp h).1], by linarith only [(abs_le.mp h).2]⟩
  have hplus (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      C * (D.ell n ^ 2)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ) < ε := by
    have ht := (scale_window_tendsto D hb hg).const_mul C
    simpa only [mul_zero, mul_assoc] using (show ∀ᶠ n in atTop,
      C * ((D.ell n ^ 2)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ)) < ε from
      ht.eventually (gt_mem_nhds (show C * 0 < ε by simpa only [mul_zero])))
  have hcomp (ε : ℝ) (hε : 0 < ε) : ∃ U d : ℝ, 0 < d ∧ ∀ᶠ M in atTop, ∀ h ≥ 0,
      torusPressure (D.side M) (mass M + ε) g h - torusPressure (D.side M) (mass M + ε) g 0 ≤ U * h ^ 2 ∧
      d * h - Real.log 2 / (D.side M : ℝ) ^ 4 ≤
        torusPressure (D.side M) (mass M - ε) g h - torusPressure (D.side M) (mass M - ε) g 0 := by
    have hbelow := (scale_below_tendsto D hb hg hE.le (zero_le_one.trans hA)).eventually (gt_mem_nhds hε)
    obtain ⟨n, hn, hnplus, hnbelow⟩ := ((eventually_ge_atTop (1 : ℕ)).and ((hplus ε hε).and hbelow)).exists
    obtain ⟨M₀, hstop⟩ := hstops n hn
    have hell : 0 < D.ell n := pow_pos (Nat.cast_pos.mpr D.b_pos) _
    refine ⟨B * D.ell n ^ 2, c * (D.ell n)⁻¹ * (g⁻¹ + n) ^ (-(1 / 2 : ℝ)), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop n, eventually_ge_atTop M₀] with M hM hM₀
    obtain ⟨plus, minus, hclose, _, hclose', _, hp', hm'⟩ := hstop M hM
    intro h hh
    have hpMass : plus ≤ mass M + ε := by linarith only [(abs_le.mp hclose).2, hnplus]
    have hmMass : mass M - ε ≤ minus := by linarith only [hclose', hnbelow]
    have hmono := critical_pressure_mass_antitone (N := D.side M) hd hGKS hg hh
    exact ⟨(hmono hpMass).trans (hp' h hh), (hm' hM₀ h hh).trans (hmono hmMass)⟩
  obtain ⟨a, ha, habove, hbelow⟩ := critical_phase_limit hd hGKS hext hp hg
    (critical_side_tendsto D hb) hbounded hcomp
  refine ⟨a, ha, ?_, habove, hbelow, ?_⟩
  · have hl := (ha.sub_const center).abs
    have hr := ((scale_inverse_tendsto D hb).const_add (g ^ 2)).const_mul C
    rw [add_zero] at hr
    exact le_of_tendsto_of_tendsto hl hr ((eventually_ge_atTop 1).mono hmass)
  · intro m hm
    let ε := (m - a) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨n, hn, hnplus⟩ := ((eventually_ge_atTop (1 : ℕ)).and (hplus ε hε)).exists
    obtain ⟨M₀, hstop⟩ := hstops n hn
    refine ⟨n, hn, ?_⟩
    filter_upwards [eventually_ge_atTop n, ha.eventually
      (gt_mem_nhds (show a < m - ε by dsimp [ε]; linarith))] with M hM hmassM
    obtain ⟨plus, _, hclose, _, _, hsum, _, _⟩ := hstop M hM
    have hpm : plus ≤ m := by linarith only [(abs_le.mp hclose).2, hnplus, hmassM]
    refine (Finset.sum_le_sum fun x _ => ?_).trans hsum
    let N := D.side M
    have h := ((hGKS g hg).1 N (SiteData.uniform plus 0) (SiteData.uniform m 0)
      2 (![0, x]) (fun _ => le_rfl) (fun _ _ => zero_le_one)).2.2 (fun _ => hpm)
      (fun _ => rfl) (fun _ _ => rfl)
    have hbridge (lam : ℝ) : dataTorusGibbs N g (SiteData.uniform lam 0) = torusGibbs N lam g := by
      rw [← torusGibbsField_zero]
      simp only [dataTorusGibbs, torusGibbsField, dataTorusEnergy_uniform]
    simpa only [hbridge, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

end Phi44.Proofs
