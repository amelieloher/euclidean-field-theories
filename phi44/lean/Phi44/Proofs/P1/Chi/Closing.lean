module

public import Phi44.Statements.P1.SusceptibilityAsymptotics
public import Phi44.Statements.Foundations.P1.Gibbs
public import Phi44.Proofs.P1.Chi.MassLimit
import Phi44.Proofs.P1.Chi.Asymptotic
import Phi44.Proofs.P1.Chi.Interpolate
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the stop estimates to the full right limit

The uniform rescaled mass estimate (line 3026) and the uniform susceptibility
at those masses (line 2992) give the logarithmic formula on the stop
intervals. Interpolation gives the full right limit (line 3033).
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

public theorem chi_scale_tendsto_zero {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) :
    Tendsto (chi_stop_scale q) atTop (𝓝 0) := by
  have hn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq]
  have hmaj := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hn).tendsto_atTop_zero
  have hmaj' : Tendsto (fun n : ℕ => q ^ n * (n : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_one, mul_comm] using hmaj
  refine tendsto_const_nhds.squeeze' hmaj' (Eventually.of_forall fun n => by
    unfold chi_stop_scale; positivity) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
  exact (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)

private theorem chi_scale_adjacent {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n => chi_stop_scale q (n + 1) / chi_stop_scale q n) atTop (𝓝 q) := by
  have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (1 : ℝ)
  rw [add_zero] at h
  have hp := ((Real.continuousAt_rpow_const 1 (1 / 3 : ℝ) (Or.inl one_ne_zero)).tendsto.comp h).const_mul q
  rw [Real.one_rpow, mul_one] at hp
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : 1 + (n : ℝ)⁻¹ = ((n + 1 : ℕ) : ℝ) / n := by
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self hn'.ne', one_div]
  change q * (1 + (n : ℝ)⁻¹) ^ (1 / 3 : ℝ) = _
  rw [he, Real.div_rpow (by positivity) hn'.le, chi_stop_scale, chi_stop_scale, pow_succ]
  field_simp [(pow_pos hq n).ne', (Real.rpow_pos_of_pos hn' (1 / 3 : ℝ)).ne']

private theorem chi_all_choices_uniform {Y : Type*} [Nonempty Y] (f : ℕ → Y → ℝ) {a : ℝ}
    (h : ∀ y : ℕ → Y, Tendsto (fun n => f n (y n)) atTop (𝓝 a)) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ y, |f n y - a| < δ := by
  classical
  intro δ hδ
  by_contra! hfail
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop hfail
  choose y hy using hbad
  let x := Function.extend σ y (fun _ => Classical.choice (inferInstance : Nonempty Y))
  have hh := (h x).comp hσ.tendsto_atTop
  have ht := Metric.tendsto_nhds.mp hh δ hδ
  obtain ⟨n, hn⟩ := ht.exists
  rw [Function.comp_apply, show x (σ n) = y n from hσ.injective.extend_apply _ _ _,
    Real.dist_eq] at hn
  exact (hy n).not_gt hn

/-- The uniform stop estimates imply the right susceptibility limit at a
fixed bare coupling. -/
public theorem chi_limit_from_stops {g q θ A : ℝ} (hg : 0 < g) (hq : 0 < q) (hq₁ : q < 1)
    (hθ : 0 < θ) (hA : 0 < A) (hlaw : CriticalLawWellDefined g) (hanti : SusceptibilityAntitone.Stmt)
    {Λ : ℕ → ℝ → ℝ} (hcont : ∀ᶠ n in atTop, ContinuousOn (Λ n) (Set.Icc (q * θ) θ))
    (hmass : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (q * θ) θ,
      |(Λ n t - criticalMass g) / chi_stop_scale q n - A * t| < ε)
    (hchi : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (q * θ) θ,
      |(susceptibility g (Λ n t)).toReal * t * q ^ n - 1| < ε) :
    Tendsto (fun lam => (susceptibility g lam).toReal * (lam - criticalMass g) /
      |Real.log (lam - criticalMass g)| ^ (1 / 3 : ℝ))
      (𝓝[>] criticalMass g) (𝓝 (A / |Real.log q| ^ (1 / 3 : ℝ))) := by
  let c := criticalMass g
  let f (x : ℝ) := (susceptibility g (c + x)).toReal
  let I := Set.Icc (q * θ) θ
  let x (n : ℕ) (t : I) := Λ n t - c
  let C := A / |Real.log q| ^ (1 / 3 : ℝ)
  have hlo : 0 < q * θ := mul_pos hq hθ
  have hwidth : q * θ < θ := mul_lt_of_lt_one_left hθ hq₁
  let : Nonempty I := ⟨⟨θ, ⟨hwidth.le, le_rfl⟩⟩⟩
  have hu (n : ℕ) (hn : 0 < n) : 0 < chi_stop_scale q n :=
    mul_pos (pow_pos hq _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have hpos : ∀ᶠ n in atTop, ∀ t : I, 0 < x n t := by
    filter_upwards [hmass (A * (q * θ) / 2) (by positivity), eventually_gt_atTop (0 : ℕ)]
      with n hFn hn t
    have hh := (abs_lt.mp (hFn t t.2)).1
    have ha := mul_le_mul_of_nonneg_left t.2.1 hA.le
    have hp : 0 < x n t / chi_stop_scale q n := by
      change 0 < (Λ n t - c) / chi_stop_scale q n
      nlinarith only [hh, ha, mul_pos hA hlo]
    exact (div_pos_iff.mp hp).resolve_right (fun h => (hu n hn).not_gt h.2) |>.1
  have hfit : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : I,
      |f (x n t) * x n t / |Real.log (x n t)| ^ (1 / 3 : ℝ) - C| < ε := by
    apply chi_all_choices_uniform
    intro t
    let a (n : ℕ) := x n (t n) / (chi_stop_scale q n * (t n : ℝ))
    have ha : Tendsto a atTop (𝓝 A) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hmass (ε * (q * θ)) (mul_pos hε hlo)] with n hn
      have ht : 0 < (t n : ℝ) := hlo.trans_le (t n).2.1
      have hh := hn (t n) (t n).2
      rw [Real.dist_eq]
      change |x n (t n) / (chi_stop_scale q n * (t n : ℝ)) - A| < ε
      rw [← div_div, div_sub' ht.ne', abs_div, abs_of_pos ht, div_lt_iff₀ ht, mul_comm (t n : ℝ) A]
      exact hh.trans_le (mul_le_mul_of_nonneg_left (t n).2.1 hε.le)
    have hxeq : ∀ᶠ n in atTop, x n (t n) =
        a n * (t n : ℝ) * q ^ n * (n : ℝ) ^ (1 / 3 : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have ht : 0 < (t n : ℝ) := hlo.trans_le (t n).2.1
      dsimp only [a]
      rw [mul_assoc, ← chi_stop_scale, mul_assoc, mul_comm (t n : ℝ) (chi_stop_scale q n),
        div_mul_cancel₀ _ (mul_ne_zero (hu n hn).ne' ht.ne')]
    have hfc : Tendsto (fun n => f (x n (t n)) * (t n : ℝ) * q ^ n) atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hchi ε hε] with n hn
      have heq : c + x n (t n) = Λ n (t n) := by dsimp [x]; ring
      simpa only [Real.dist_eq, f, heq] using hn (t n) (t n).2
    exact chi_normalized_stop_limit hA ha hlo (fun n => (t n).2) hq hq₁ hxeq hfc
  let a : I := ⟨q * θ, ⟨le_rfl, hwidth.le⟩⟩
  let b : I := ⟨θ, ⟨hwidth.le, le_rfl⟩⟩
  have hres (t : I) :
      Tendsto (fun n => x n t / chi_stop_scale q n) atTop (𝓝 (A * (t : ℝ))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hmass ε hε] with n hn
    simpa only [Real.dist_eq, x] using hn t t.2
  have hab : ∀ᶠ n in atTop, x n a ≤ x n b := by
    have ht := (hres b).sub (hres a)
    have hp : 0 < A * (b : ℝ) - A * (a : ℝ) := sub_pos.mpr (mul_lt_mul_of_pos_left hwidth hA)
    filter_upwards [ht.eventually_const_lt hp, eventually_gt_atTop (0 : ℕ)] with n hn hp
    exact ((div_lt_div_iff_of_pos_right (hu n hp)).mp (sub_pos.mp hn)).le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpos.and (hab.and hcont))
  let l (n : ℕ) := x (n + N) a
  let u (n : ℕ) := x (n + N) b
  have hshift := tendsto_add_atTop_nat N
  have hl (n : ℕ) : 0 < l n := (hN _ (Nat.le_add_left _ _)).1 a
  have hle (n : ℕ) : l n ≤ u n := (hN _ (Nat.le_add_left _ _)).2.1
  have hUL : Tendsto (fun n => x n b) atTop (𝓝 0) := by
    have hh := (hres b).mul (chi_scale_tendsto_zero hq.le hq₁)
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (hu n hn).ne'
  have hgaps : Tendsto (fun n => l n / u (n + 1)) atTop (𝓝 1) := by
    have hNext := ((hres b).comp (tendsto_add_atTop_nat 1)).mul (chi_scale_adjacent hq)
    have hh := (hres a).div hNext (by change A * θ * q ≠ 0; positivity)
    have heq : A * (a : ℝ) / (A * (b : ℝ) * q) = 1 := by
      change A * (q * θ) / (A * θ * q) = 1
      field_simp [hA.ne', hq.ne', hθ.ne']
    rw [heq] at hh
    have hh' : Tendsto (fun n => x n a / x (n + 1) b) atTop (𝓝 1) := by
      refine hh.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      change (x n a / chi_stop_scale q n) /
        (x (n + 1) b / chi_stop_scale q (n + 1) *
          (chi_stop_scale q (n + 1) / chi_stop_scale q n)) = _
      rw [show x (n + 1) b / chi_stop_scale q (n + 1) *
          (chi_stop_scale q (n + 1) / chi_stop_scale q n) = x (n + 1) b / chi_stop_scale q n by
        rw [← mul_div_assoc, div_mul_cancel₀ _ (hu (n + 1) (by omega)).ne']]
      exact div_div_div_cancel_right₀ (hu n hn).ne' _ _
    refine (hh'.comp hshift).congr fun n => ?_
    simp only [Function.comp_apply, l, u, Nat.add_right_comm]
  have hI : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Set.Icc (l n) (u n),
      |f z * z / |Real.log z| ^ (1 / 3 : ℝ) - C| < ε := by
    intro ε hε
    filter_upwards [hshift.eventually (hfit ε hε)] with n hn z hz
    have hcn := ((hN _ (Nat.le_add_left N n)).2.2).sub (continuousOn_const (c := c))
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc hwidth.le hcn hz
    exact htz ▸ hn ⟨t, ht⟩
  have hfa : AntitoneOn f (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hf := (hlaw.susceptibility_lt_top_iff (c + x)).2 (lt_add_of_pos_right c hx)
    exact ENNReal.toReal_mono hf.ne (hanti g hg (add_le_add le_rfl hxy))
  have hzero := chi_log_tendsto_of_stop_intervals hfa (fun _ _ => ENNReal.toReal_nonneg)
    hl hle (hUL.comp hshift) hI hgaps
  have ht : Tendsto (fun lam => lam - c) (𝓝[>] c) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous fun lam : ℝ => lam - c := continuous_id.sub continuous_const
      have hh := (hcont.continuousAt (x := c)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi c))
      simpa only [sub_self] using hh
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact sub_pos.mpr hlam
  refine (hzero.comp ht).congr fun lam => ?_
  simp only [Function.comp_apply, f, add_sub_cancel, c]

end Phi44.Proofs
