module

public import Phi44.Proofs.S1314.Cubic.PeriodicIntegralLimit

/-!
# The massless Riemann sum at a fixed level

The limiting integral is the massless periodic expression in
line 4861. The reflected unit-cube chart integrates with the
normalized angular measure from that line.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs

/-- The fixed-level Fourier sum converges uniformly on compact
positive rate bands and the physical stiffness interval. The
massless angular expression is integrable. -/
public theorem cubic_fixed_level_riemann_limit (hG : GaussianReference.Stmt) (ha : GaussianReference.alias.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {umin : ℝ} (hmin : 0 < umin) :
    (∀ ν ∈ Icc (1 / 2 : ℝ) 2, ∀ u ∈ Icc umin 1, IntegrableOn
      (fun x => cubicAngularWeight (b ^ m) (tau b m) ν 0 u (cubicAngularChart x)) cubicUnitCube volume) ∧
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∃ t₀ > (0 : ℝ), ∀ N ≥ N₀, ∀ [NeZero N], Even N →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 2, ∀ t ∈ Ioc (0 : ℝ) 1, t ≤ t₀ → 1 ≤ t * (N : ℝ) ^ 2 →
      ∀ u ∈ Icc umin 1,
      |(∑ p, ∑ q, cubicReferenceIntegrand b m N ν t u p q) / (N : ℝ) ^ 8 -
        cubicMasslessAngularIntegral (b ^ m) (tau b m) u ν| ≤ ε := by
  have : NeZero (b ^ m) := ⟨pow_ne_zero _ (NeZero.ne b)⟩
  let s := b ^ m
  let τ := tau b m
  have hτ : τ ∈ Icc 0 2 := tau_mem_Icc hb m
  obtain ⟨B, _, e₀, he₀, hBnd⟩ := cubic_periodic_integral_bounded hG ha hb ho m hmin
  let e (n : ℕ) := e₀ / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he_le (n : ℕ) : e n ≤ e₀ := div_le_self he₀.le (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have heAnti : Antitone e := by
    intro n k h
    exact div_le_div_of_nonneg_left he₀.le (by positivity) (add_le_add (Nat.cast_le.mpr h) le_rfl)
  have hLim : Tendsto e atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hh := (tendsto_inv_atTop_zero.comp h).const_mul e₀
    simpa only [e, div_eq_mul_inv, Function.comp_apply, mul_zero] using hh
  let I (u ν : ℝ) (n : ℕ) := cubicRegularIntegral s τ umin (e n) u ν
  let J (u ν : ℝ) := cubicMasslessAngularIntegral s τ u ν
  have hInt (ν : ℝ) (hν : ν ∈ Icc (1 / 2 : ℝ) 2) (u : ℝ) (hu : u ∈ Icc umin 1) :
      IntegrableOn (fun x => cubicAngularWeight s τ ν 0 u (cubicAngularChart x)) cubicUnitCube volume ∧
      Tendsto (I u ν) atTop (𝓝 (J u ν)) := by
    exact cubic_regular_integral_tendsto (s := s) ho.pow hτ hmin hu.1 hν e he heAnti hLim
      (fun n => hBnd (e n) ⟨he n, he_le n⟩ ν hν u hu)
  refine ⟨fun ν hν u hu => (hInt ν hν u hu).1, ?_⟩
  intro ε hε
  obtain ⟨e₁, he₁, hApprox⟩ := cubic_periodic_approximation hG ha hb ho m hmin
    (show 0 < ε / 4 by positivity)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hLim.eventually (gt_mem_nhds he₁))
  obtain ⟨N₀, t₀, ht₀, hFinal⟩ := hApprox (e n₀) ⟨he n₀, (hn₀ n₀ le_rfl).le⟩
  have hReg (ν : ℝ) (hν : ν ∈ Icc (1 / 2 : ℝ) 2) (u : ℝ) (hu : u ∈ Icc umin 1) :
      |I u ν n₀ - J u ν| ≤ ε / 2 := by
    have hSeq := (hInt ν hν u hu).2
    have hLim' : Tendsto (fun n => |I u ν n₀ - I u ν n|) atTop (𝓝 |I u ν n₀ - J u ν|) :=
      (tendsto_const_nhds.sub hSeq).abs
    apply le_of_tendsto hLim'
    filter_upwards [eventually_ge_atTop n₀] with n hn
    obtain ⟨N', t', ht', hA⟩ := hApprox (e n) ⟨he n, (hn₀ n hn).le⟩
    obtain ⟨N, hN, _, hEven, t, ht, ht₁, hm⟩ := cubic_grid_with_small_mass (max N₀ N') (lt_min ht₀ ht')
    let S := (∑ p, ∑ q, cubicReferenceIntegrand b m N ν t u p q) / (N : ℝ) ^ 8
    have h₁ : |S - I u ν n₀| ≤ ε / 4 := hFinal N ((le_max_left ..).trans hN)
      hEven ν hν t ht (ht₁.trans (min_le_left ..)) hm u hu
    have h₂ : |S - I u ν n| ≤ ε / 4 := hA N ((le_max_right ..).trans hN)
      hEven ν hν t ht (ht₁.trans (min_le_right ..)) hm u hu
    rw [abs_sub_comm] at h₁
    exact ((abs_sub_le (I u ν n₀) S (I u ν n)).trans (add_le_add h₁ h₂)).trans_eq (by ring)
  refine ⟨N₀, t₀, ht₀, ?_⟩
  intro N hN _ hEven ν hν t ht ht₁ hm u hu
  have h := hFinal N hN hEven ν hν t ht ht₁ hm u hu
  exact ((abs_sub_le _ (I u ν n₀) _).trans (add_le_add h (hReg ν hν u hu))).trans (by linarith only [hε])

end Phi44.Proofs
