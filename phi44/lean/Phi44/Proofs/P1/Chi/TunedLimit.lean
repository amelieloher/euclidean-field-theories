module

public import Phi44.Proofs.P1.Chi.StopDepth
import Phi44.Proofs.P1.Chi.Tangent
import Phi44.Proofs.P1.Chi.StopBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Limit of the tuned mass derivative

The tuned ratio gives a Cauchy sequence of limiting normalized derivatives.
The error at level zero gives the bounds on the amplitude prefactor in
paper lines 3024 and 3035.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

variable {D : TunedSetup} {g c C E : ℝ} (R : ChiRegularStops D g c C E)

/-- The tuned derivatives have a positive limiting value. The initial
coordinate errors and the tuned ratio control its normalization. -/
public theorem chi_tuned_derivative_limit (hg : 0 < g) (hc : 0 < c) (hC : 0 < C) (hE : 0 < E)
    (hsmall : E * C * g ≤ 1 / 2)
    {K : ℕ} {a B : ℝ} (ha : 0 < a)
    (hz : ∀ M (s : Stop D.b D.θ M), K ≤ s.n → ∀ i ≤ s.n,
      a ≤ (R.coords M s).normalizedDerivative i ∧ (R.coords M s).normalizedDerivative i ≤ B)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {Z : ℕ → ℝ} {g₀ : ℝ}
    (hZ : ∀ i, Tendsto (fun j => (R.coords (σ j + 1) (R.atLast (σ j + 1) (Nat.succ_pos _))).normalizedDerivative i)
      atTop (𝓝 (Z i)))
    (hg₀ : Tendsto (fun j => let T := R.coords (σ j + 1) (R.atLast (σ j + 1) (Nat.succ_pos _));
      T.coupling 0 T.mass) atTop (𝓝 g₀)) :
    ∃ Zinf : ℝ, a ≤ Zinf ∧ Tendsto Z atTop (𝓝 Zinf) ∧
      0 < g₀ ∧ |g₀ - g| ≤ C * g ^ 2 ∧
      |Z 0 * g₀ ^ (1 / 3 : ℝ) - 1| ≤ C * g ∧
      |Zinf - Z 0| ≤ (4 * E * C) * g * Z 0 := by
  let M (j : ℕ) := σ j + 1
  let T (j : ℕ) := R.coords (M j) (R.atLast (M j) (Nat.succ_pos _))
  have hM : Tendsto M atTop atTop := (tendsto_add_atTop_nat 1).comp hσ.tendsto_atTop
  have hzb (i : ℕ) : ∀ᶠ j in atTop, a ≤ (T j).normalizedDerivative i ∧ (T j).normalizedDerivative i ≤ B := by
    filter_upwards [tendsto_atTop.1 hM (max i K)] with j hj
    exact hz (M j) (R.atLast (M j) (Nat.succ_pos _)) ((le_max_right _ _).trans hj) i ((le_max_left _ _).trans hj)
  have hlo (i : ℕ) : a ≤ Z i :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hZ i) ((hzb i).mono fun _ hj => hj.1)
  have hhi (i : ℕ) : Z i ≤ B := le_of_tendsto (hZ i) ((hzb i).mono fun _ hj => hj.2)
  let e (i : ℕ) := 4 * E * C / (g⁻¹ + i)
  have he : Tendsto e atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => g⁻¹ + (n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have h := hh.inv_tendsto_atTop.const_mul (4 * E * C)
    rw [mul_zero] at h
    exact h
  have hr (i k : ℕ) (hik : i ≤ k) : |Z k - Z i| ≤ e i * Z i := by
    apply le_of_tendsto_of_tendsto ((hZ k).sub (hZ i)).abs ((hZ i).const_mul (e i))
    filter_upwards [tendsto_atTop.1 hM k, hzb i] with j hj hzj
    let s := R.atLast (M j) (Nat.succ_pos _)
    have hT (l : ℕ) (hl : l ≤ s.n) :
        E * (T j).coupling l (T j).mass ≤ E * (C / (g⁻¹ + l)) :=
      mul_le_mul_of_nonneg_left ((T j).bounds l hl).2.1 hE.le
    have hT₀ (l : ℕ) (hl : l ≤ s.n) : E * (T j).coupling l (T j).mass ≤ 1 / 2 := by
      refine (hT l hl).trans ?_
      have hh := div_le_div_of_nonneg_left hC.le (inv_pos.mpr hg)
        (le_add_of_nonneg_right (Nat.cast_nonneg l) : g⁻¹ ≤ g⁻¹ + l)
      rw [div_inv_eq_mul] at hh
      exact (mul_le_mul_of_nonneg_left hh hE.le).trans (by rwa [← mul_assoc])
    have hRatio := (chi_intermediate_derivative_bound (ha.trans_le hzj.1)
      (hT₀ i (hik.trans hj)) (hT₀ k hj) (R.ratio (M j) s i (hik.trans hj)) (R.ratio (M j) s k hj)).2
    have hDom : C / (g⁻¹ + (k : ℝ)) ≤ C / (g⁻¹ + (i : ℝ)) :=
      div_le_div_of_nonneg_left hC.le (by positivity)
        (add_le_add le_rfl (Nat.cast_le.mpr hik))
    have hRate : 2 * (E * (T j).coupling i (T j).mass + E * (T j).coupling k (T j).mass) ≤ e i := by
      have hh := add_le_add (hT i (hik.trans hj)) ((hT k hj).trans (mul_le_mul_of_nonneg_left hDom hE.le))
      refine (mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq ?_
      dsimp only [e]
      ring
    exact hRatio.trans (mul_le_mul_of_nonneg_right hRate (ha.le.trans hzj.1))
  obtain ⟨Zinf, hZA, hZinf, hRatio⟩ := chi_tuned_ratio_limit ha hlo hhi he hr
  have hgp : c * g ≤ g₀ := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hg₀
    intro j
    simpa only [Nat.cast_zero, add_zero, div_inv_eq_mul] using ((T j).bounds 0 (Nat.zero_le _)).1
  have hgp₀ := (mul_pos hc hg).trans_le hgp
  have hMass := (tendsto_pow_atTop_nhds_zero_of_lt_one (chi_scale_ratio_pos D).le R.q_lt_one).comp hM
  have htend : Tendsto (fun j => D.θ / (D.ell (M j)) ^ 2) atTop (𝓝 0) := by
    have hh := hMass.const_mul D.θ
    rw [mul_zero] at hh
    exact hh.congr fun j => by rw [Function.comp_apply, chi_scale_ratio_pow, div_eq_mul_inv]
  have hgc := ((htend.const_add g).const_mul (C * g))
  rw [add_zero] at hgc
  have hge : |g₀ - g| ≤ C * g ^ 2 := by
    rw [pow_two, ← mul_assoc]
    exact le_of_tendsto_of_tendsto' (hg₀.sub_const _ |>.abs) hgc (fun j => (T j).initial_coupling)
  have hzp := (Real.continuousAt_rpow_const g₀ (1 / 3 : ℝ) (Or.inl hgp₀.ne')).tendsto.comp hg₀
  have hparam := (htend.const_add g).const_mul C
  rw [add_zero] at hparam
  have hze : |Z 0 * g₀ ^ (1 / 3 : ℝ) - 1| ≤ C * g := by
    apply le_of_tendsto_of_tendsto' (((hZ 0).mul hzp).sub_const 1 |>.abs) hparam
    intro j
    let Q := T j
    change |Q.normalizedDerivative 0 * Q.coupling 0 Q.mass ^ (1 / 3 : ℝ) - 1| ≤ _
    rw [ChiStopCoordinates.normalizedDerivative, div_mul_cancel₀ _
      (Real.rpow_pos_of_pos (Q.coupling_pos hg hc (Nat.zero_le _)) _).ne']
    exact Q.initial_derivative
  refine ⟨Zinf, hZA, hZinf, hgp₀, hge, hze, (hRatio 0).trans_eq ?_⟩
  simp only [e, Nat.cast_zero, add_zero, div_inv_eq_mul]

end Phi44.Proofs
