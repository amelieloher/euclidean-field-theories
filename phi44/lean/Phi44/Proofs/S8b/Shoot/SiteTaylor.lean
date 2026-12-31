module

public import Phi44.Proofs.S8b.Shoot.SiteMoments
public import Phi44.Proofs.S8b.Shoot.CumulantBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! The moment estimate used in the one-site Taylor argument. Centering
the spin factors keeps their number out of the power of the observed field. -/

namespace Phi44.Proofs

open Finset MeasureTheory Entry
open scoped NNReal ENNReal

private theorem abs_le_mode_weight (x s : ℝ) :
    |s| ≤ (1 + |x|) * (1 + |s - x|) := by
  calc
    |s| = |x + (s - x)| := by rw [add_sub_cancel]
    _ ≤ |x| + |s - x| := abs_add_le ..
    _ ≤ _ := by
      nlinarith only [mul_nonneg (abs_nonneg x) (abs_nonneg (s - x))]

private theorem shooting_site_mode_weight_memLp
    {mass g u : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1) (hmass : -64 < mass) (hlo : -1 ≤ mass)
    [IsProbabilityMeasure (singleSiteFirstPosterior mass g u)] (p : ℝ≥0) (k : ℕ) :
    let x := mode mass hmass (√g * u) / √g
    MemLp (fun s => (1 + |s - x|) ^ k) p (singleSiteFirstPosterior mass g u) := by
  intro x
  let μ := singleSiteFirstPosterior mass g u
  rcases exists_nat_ge (p : ℝ) with ⟨n, hn⟩
  let q : ℝ≥0∞ := (n + 1 : ℕ)
  have hq : (p : ℝ≥0∞) ≤ q := by
    have hh : (p : ℝ) ≤ (n + 1 : ℕ) := hn.trans (by exact_mod_cast Nat.le_succ n)
    have hnn : p ≤ ((n + 1 : ℕ) : ℝ≥0) := by exact_mod_cast hh
    simpa only [q, ENNReal.coe_natCast] using ENNReal.coe_le_coe.mpr hnn
  have hq₀ : q ≠ 0 := by simp [q]
  have hqtop : q ≠ ∞ := by simp [q]
  apply MemLp.mono_exponent _ hq
  have hm : AEStronglyMeasurable (fun s : ℝ => (1 + |s - x|) ^ k) μ := by fun_prop
  apply (integrable_norm_rpow_iff hm hq₀ hqtop).mp
  obtain ⟨_, _, h⟩ := shooting_site_mode_weight_moments (k * (n + 1))
  have hi := (h hg hg₁ hmass hlo (u := u)).1
  have hweight (s : ℝ) : |(1 + |s - x|) ^ k| = (1 + |s - x|) ^ k := abs_of_nonneg (by positivity)
  simpa only [Real.norm_eq_abs, hweight, q, ENNReal.toReal_natCast, Real.rpow_natCast,
    ← pow_mul] using hi

/-- Uniformly in the shooting range, each non-linear monomial factor
costs its degree in the observed field. Linear spin factors can be
centered and cost no power of the observed field. -/
public theorem shooting_site_cumulant_monomial_bound (l : ℕ) (hl : 2 ≤ l)
    (c : Fin l → ℝ) (d : Fin l → ℕ) :
    ∃ C ≥ 0, ∀ {mass g u : ℝ} (_ : 0 < g) (_ : g ≤ 1)
      (_ : -1 ≤ mass) [IsProbabilityMeasure (singleSiteFirstPosterior mass g u)],
      |jointCumulant (singleSiteFirstPosterior mass g u) (fun i s => c i * s ^ d i)| ≤
        C * (1 + |u|) ^ (∑ i, if d i = 1 then 0 else d i) := by
  let N := ∑ i, d i
  let E := ∑ i, if d i = 1 then 0 else d i
  obtain ⟨M, hM, hm⟩ := shooting_site_mode_weight_moments N
  let B : ℝ := ∑ π : Finpartition (univ : Finset (Fin l)),
    (π.parts.card - 1).factorial * M ^ π.parts.card
  have hB : 0 ≤ B := sum_nonneg fun _ _ => by positivity
  let C := B * (∏ i, |c i|) * 2 ^ E
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro mass g u hg hg₁ hlo _
  have hmass : -64 < mass := by linarith only [hlo]
  let μ := singleSiteFirstPosterior mass g u
  let x := mode mass hmass (√g * u) / √g
  let D (s : ℝ) := 1 + |s - x|
  let F (i : Fin l) (s : ℝ) := c i * s ^ d i
  let S := univ.filter fun i => d i = 1
  let G (i : Fin l) (s : ℝ) := F i s - if i ∈ S then c i * x else 0
  let w (i : Fin l) := |c i| * (1 + |x|) ^ (if d i = 1 then 0 else d i)
  have hw (i : Fin l) : 0 ≤ w i := by dsimp [w]; positivity
  have hD (s : ℝ) : 1 ≤ D s := le_add_of_nonneg_right (abs_nonneg _)
  have hraw (i : Fin l) (s : ℝ) : |F i s| ≤ (|c i| * (1 + |x|) ^ d i) * D s ^ d i := by
    rw [show |F i s| = |c i| * |s| ^ d i by simp only [F, abs_mul, abs_pow],
      mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_le_mode_weight x s) _) (abs_nonneg _)
  have hF (i : Fin l) (p : ℝ≥0) : MemLp (F i) p μ := by
    have h := (shooting_site_mode_weight_memLp hg hg₁ hmass hlo p (d i) (u := u)).const_mul
      (|c i| * (1 + |x|) ^ d i)
    refine h.mono' (by dsimp [F]; fun_prop) (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs]
    exact hraw i s
  have hcenter : jointCumulant μ G = jointCumulant μ F :=
    shooting_cumulant_center hl F S (fun i => c i * x) hF
  have hG (i : Fin l) (s : ℝ) : |G i s| ≤ w i * D s ^ d i := by
    by_cases hi : d i = 1
    · have hmem : i ∈ S := by simp [S, hi]
      simp only [G, F, w, hi, hmem, ite_true, pow_zero, mul_one, pow_one]
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
    · have hmem : i ∉ S := by simp [S, hi]
      simpa only [G, w, ite_eq_right hmem, ite_eq_right hi, sub_zero] using hraw i s
  have hprod (P : Finset (Fin l)) (s : ℝ) :
      |∏ i ∈ P, G i s| ≤ (∏ i ∈ P, w i) * D s ^ N := by
    rw [abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hG i s)).trans ?_
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (hD s) (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _))
      (prod_nonneg fun i _ => hw i)
  obtain ⟨hI, hM₁⟩ := hm hg hg₁ hmass hlo (u := u)
  have hme (P : Finset (Fin l)) : Integrable (fun s => ∏ i ∈ P, G i s) μ := by
    refine (hI.const_mul (∏ i ∈ P, w i)).mono' ?_ (Filter.Eventually.of_forall fun s => ?_)
    · have hgme (i : Fin l) : Measurable (G i) := by dsimp [G, F]; fun_prop
      exact (Finset.measurable_prod P fun i _ => hgme i).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact hprod P s
  have hb (P : Finset (Fin l)) : |∫ s, ∏ i ∈ P, G i s ∂μ| ≤ M * ∏ i ∈ P, w i := by
    refine abs_integral_le_integral_abs.trans ((integral_mono (hme P).abs
      (hI.const_mul (∏ i ∈ P, w i)) (hprod P)).trans ?_)
    rw [integral_const_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left hM₁ (prod_nonneg fun i _ => hw i)
  have hprodw : (∏ i, w i) = (∏ i, |c i|) * (1 + |x|) ^ E := by
    simp only [w, E, prod_mul_distrib, prod_pow_eq_pow_sum]
  have hx := (shooting_site_centered_even_moments 0).choose_spec.2 hg hg₁ hmass hlo (u := u)
  change |jointCumulant μ F| ≤ C * (1 + |u|) ^ E
  rw [← hcenter]
  calc
    _ ≤ B * ∏ i, w i := shooting_cumulant_bound l μ G w M hme hb
    _ = B * (∏ i, |c i|) * (1 + |x|) ^ E := by rw [hprodw, mul_assoc]
    _ ≤ B * (∏ i, |c i|) * (2 * (1 + |u|)) ^ E :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith only [hx.1]) E) (by positivity)
    _ = _ := by rw [mul_pow]; unfold C; ring

end Phi44.Proofs
