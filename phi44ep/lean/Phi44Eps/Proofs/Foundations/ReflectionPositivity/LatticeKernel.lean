module

public import Phi44Eps.Proofs.Foundations.ReflectionPositivity.Symbol
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The kernel of the resolvent on `ℤ³`

`stepOp_latticeResolvent`: `(-Δ+s)G = δ₀` for `G(x) = (2π)⁻³ ∫ (ω₀(p)+s)⁻¹ cos(p·x) dp`; only Fubini for a product of three functions of one variable is used. `summable_latticeResolvent`: `G` is summable. It is
bounded, so its sums over boxes grow polynomially, and the equation gives `S(n) ≤ (s+6)⁻¹ + 6(s+6)⁻¹ S(n+1)`.
-/

public section

open Finset MeasureTheory

namespace Phi44Eps.Proofs.ResolventReflection

/-- The kernel of `(-Δ+s)⁻¹` on `ℤ³`. -/
@[expose] noncomputable def latticeResolvent (s : ℝ) (x : Site) : ℝ := laplaceKernel (fun u => (u + s)⁻¹) x

/-! ### The zone and the characters -/

private theorem zone_eq_preimage : brillouinZone = WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 3 => -Real.pi) (fun _ => Real.pi) := by
  ext p
  simp only [brillouinZone, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def, forall_and]

private theorem isCompact_zone : IsCompact brillouinZone := by
  rw [zone_eq_preimage]
  exact (PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).isCompact_preimage.mpr isCompact_Icc

private theorem integral_exp_line (m : ℤ) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi, Complex.exp (Complex.I * m * (θ : ℂ)) = if m = 0 then 2 * (Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with hm
  · subst hm; simp; ring
  · have hc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hm)
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (Complex.I * m * (Real.pi : ℂ)) = Complex.exp (Complex.I * m * ((-Real.pi : ℝ) : ℂ)) := by
      rw [show Complex.I * m * (Real.pi : ℂ) = Complex.I * m * ((-Real.pi : ℝ) : ℂ) + m * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this, sub_self, zero_div]

private theorem continuous_momentumDot (x : Site) : Continuous fun p : Space => momentumDot p x := by
  unfold momentumDot; fun_prop

private theorem integral_zone_exp (x : Site) :
    ∫ p in brillouinZone, Complex.exp ((momentumDot p x : ℂ) * Complex.I) = if x = 0 then (2 * Real.pi : ℂ) ^ 3 else 0 := by
  have hlp := (PiLp.volume_preserving_ofLp (Fin 3)).restrict_preimage
    (measurableSet_Icc (a := fun _ : Fin 3 => -Real.pi) (b := fun _ => Real.pi))
  have h1 (p : Space) : Complex.exp ((momentumDot p x : ℂ) * Complex.I) = ∏ k, Complex.exp (Complex.I * (x k : ℤ) * ((WithLp.ofLp p k : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum, momentumDot]
    congr 1
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun k _ => by ring
  simp only [h1]
  rw [zone_eq_preimage, ← integral_map (φ := WithLp.ofLp) (f := fun q : Fin 3 → ℝ => ∏ k, Complex.exp (Complex.I * (x k : ℤ) * ((q k : ℝ) : ℂ)))
    hlp.measurable.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable, hlp.map_eq, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun (k : Fin 3) (t : ℝ) => Complex.exp (Complex.I * (x k : ℤ) * (t : ℂ)))]
  simp only [integral_exp_line]
  split_ifs with h
  · subst h; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ k) (ite_eq_right hk)

private theorem integral_zone_cos (x : Site) : ∫ p in brillouinZone, Real.cos (momentumDot p x) = if x = 0 then (2 * Real.pi) ^ 3 else 0 := by
  have hc : Continuous fun p : Space => Complex.exp ((momentumDot p x : ℂ) * Complex.I) := by
    have := continuous_momentumDot x
    fun_prop
  have hi : Integrable (fun p : Space => Complex.exp ((momentumDot p x : ℂ) * Complex.I)) (volume.restrict brillouinZone) :=
    hc.continuousOn.integrableOn_compact isCompact_zone
  have h := Complex.reCLM.integral_comp_comm hi
  simp only [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re] at h
  rw [h, integral_zone_exp]
  split_ifs
  · norm_cast
  · rfl

/-! ### The equation -/

private theorem integrable_resolvent {s : ℝ} (hs : 0 < s) (x : Site) :
    Integrable (fun p => (lapSymbol p + s)⁻¹ * Real.cos (momentumDot p x)) (volume.restrict brillouinZone) := by
  have h1 : Continuous fun p : Space => lapSymbol p + s := by unfold lapSymbol; fun_prop
  have h2 := continuous_momentumDot x
  exact ((h1.inv₀ fun p => (add_pos_of_nonneg_of_pos (lapSymbol_nonneg p) hs).ne').mul (Real.continuous_cos.comp h2)).continuousOn.integrableOn_compact
    isCompact_zone

private theorem momentumDot_add_single (p : Space) (x : Site) (i : Fin 3) : momentumDot p (x + Pi.single i 1) = momentumDot p x + p i := by
  simp [momentumDot, mul_add, sum_add_distrib, Pi.single_apply]

private theorem momentumDot_sub_single (p : Space) (x : Site) (i : Fin 3) : momentumDot p (x - Pi.single i 1) = momentumDot p x - p i := by
  simp [momentumDot, mul_sub, sum_sub_distrib, Pi.single_apply]

/-- `(-Δ+s)G = δ₀` on `ℤ³`. -/
theorem stepOp_latticeResolvent {s : ℝ} (hs : 0 < s) (x : Site) :
    stepOp (fun i : Fin 3 => (Pi.single i 1 : Site)) s (latticeResolvent s) x = if x = 0 then 1 else 0 := by
  have I := integrable_resolvent hs
  have key : s * (∫ p in brillouinZone, (lapSymbol p + s)⁻¹ * Real.cos (momentumDot p x)) +
      ∑ i : Fin 3, (2 * (∫ p in brillouinZone, (lapSymbol p + s)⁻¹ * Real.cos (momentumDot p x)) -
        (∫ p in brillouinZone, (lapSymbol p + s)⁻¹ * Real.cos (momentumDot p (x + Pi.single i 1))) -
        ∫ p in brillouinZone, (lapSymbol p + s)⁻¹ * Real.cos (momentumDot p (x - Pi.single i 1))) = if x = 0 then (2 * Real.pi) ^ 3 else 0 := by
    have hi (i : Fin 3) : Integrable (fun p => 2 * ((lapSymbol p + s)⁻¹ * Real.cos (momentumDot p x)) -
        (lapSymbol p + s)⁻¹ * Real.cos (momentumDot p (x + Pi.single i 1)) - (lapSymbol p + s)⁻¹ * Real.cos (momentumDot p (x - Pi.single i 1)))
        (volume.restrict brillouinZone) := (((I x).const_mul 2).sub (I (x + Pi.single i 1))).sub (I (x - Pi.single i 1))
    have hj (i : Fin 3) : Integrable (fun p => 2 * ((lapSymbol p + s)⁻¹ * Real.cos (momentumDot p x)) -
        (lapSymbol p + s)⁻¹ * Real.cos (momentumDot p (x + Pi.single i 1))) (volume.restrict brillouinZone) :=
      ((I x).const_mul 2).sub (I (x + Pi.single i 1))
    calc _ = ∫ p in brillouinZone, (s * ((lapSymbol p + s)⁻¹ * Real.cos (momentumDot p x)) +
          ∑ i : Fin 3, (2 * ((lapSymbol p + s)⁻¹ * Real.cos (momentumDot p x)) - (lapSymbol p + s)⁻¹ * Real.cos (momentumDot p (x + Pi.single i 1)) -
            (lapSymbol p + s)⁻¹ * Real.cos (momentumDot p (x - Pi.single i 1)))) := by
          rw [integral_add ((I x).const_mul s) (integrable_finsetSum _ fun i _ => hi i), integral_const_mul, integral_finsetSum _ fun i _ => hi i]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [integral_sub (hj i) (I _), integral_sub ((I x).const_mul 2) (I _), integral_const_mul]
      _ = ∫ p in brillouinZone, Real.cos (momentumDot p x) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          simp only [momentumDot_add_single, momentumDot_sub_single]
          exact symbol_identity hs p _
      _ = _ := integral_zone_cos x
  have hpi := Real.pi_pos
  unfold stepOp latticeResolvent laplaceKernel
  calc _ = (2 * Real.pi)⁻¹ ^ 3 * (if x = 0 then (2 * Real.pi) ^ 3 else 0) := by
        rw [← key, mul_add, mul_sum]
        congr 1
        · ring
        · exact sum_congr rfl fun i _ => by ring
    _ = _ := by
        split_ifs
        · rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
        · rw [mul_zero]

/-! ### Summability -/

private theorem latticeResolvent_bounded {s : ℝ} (hs : 0 < s) : ∃ M, ∀ x, |latticeResolvent s x| ≤ M := by
  refine ⟨(2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, (lapSymbol p + s)⁻¹, fun x => ?_⟩
  have hpi := Real.pi_pos
  have h0 := integrable_resolvent hs 0
  simp only [momentumDot, Pi.zero_apply, Int.cast_zero, mul_zero, sum_const_zero, Real.cos_zero, mul_one] at h0
  rw [latticeResolvent, laplaceKernel, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹ ^ 3)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine norm_integral_le_of_norm_le (μ := volume.restrict brillouinZone) (f := fun p => (lapSymbol p + s)⁻¹ * Real.cos (momentumDot p x)) h0 (Filter.Eventually.of_forall fun p => ?_)
  have hp : 0 < (lapSymbol p + s)⁻¹ := inv_pos.mpr (add_pos_of_nonneg_of_pos (lapSymbol_nonneg p) hs)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  exact mul_le_of_le_one_right hp.le (Real.abs_cos_le_one _)

private theorem mem_box {n : ℕ} {x : Site} : x ∈ box n ↔ ∀ k, |x k| ≤ n := by
  simp only [box, Fintype.mem_piFinset, mem_Icc, abs_le]

private theorem card_box (n : ℕ) : ((box n).card : ℝ) = (2 * n + 1) ^ 3 := by
  have h : (Icc (-(n : ℤ)) n).card = 2 * n + 1 := by rw [Int.card_Icc]; omega
  rw [box, Fintype.card_piFinset]
  simp only [h, prod_const, card_univ, Fintype.card_fin]
  push_cast
  ring

/-- A sum over a box after a step is at most the sum over the next box. -/
private theorem sum_box_shift {g : Site → ℝ} (hg : ∀ x, 0 ≤ g x) (n : ℕ) {a : Site} (ha : ∀ k, |a k| ≤ 1) :
    ∑ x ∈ box n, g (x + a) ≤ ∑ x ∈ box (n + 1), g x := by
  refine (sum_map (box n) (addRightEmbedding a) g).symm.trans_le ?_
  refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun x _ _ => hg x
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  rw [mem_box] at hx ⊢
  intro k
  have h1 := abs_add_le (x k) (a k)
  have h2 := hx k
  have h3 := ha k
  simp only [addRightEmbedding_apply, Pi.add_apply]
  push_cast
  omega

private theorem abs_single_le (i k : Fin 3) : |(Pi.single i 1 : Site) k| ≤ 1 := by
  rw [Pi.single_apply]; split_ifs <;> simp

/-- The recursion for the sums over boxes. -/
private theorem sum_box_step {s : ℝ} (hs : 0 < s) {G : Site → ℝ} (hG : ∀ x, stepOp (fun i : Fin 3 => (Pi.single i 1 : Site)) s G x = if x = 0 then 1 else 0)
    (n : ℕ) : (s + 6) * ∑ x ∈ box n, |G x| ≤ 1 + 6 * ∑ x ∈ box (n + 1), |G x| := by
  have h1 (x : Site) : (s + 6) * |G x| ≤ (if x = 0 then 1 else 0) + ∑ i : Fin 3, (|G (x + Pi.single i 1)| + |G (x + -Pi.single i 1)|) := by
    have h := hG x
    have h2 : (s + 6) * G x = (if x = 0 then 1 else 0) + ∑ i : Fin 3, (G (x + Pi.single i 1) + G (x + -Pi.single i 1)) := by
      rw [← h, stepOp, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [← sub_eq_add_neg]
      ring
    rw [← abs_of_pos (by positivity : 0 < s + 6), ← abs_mul, h2]
    refine (abs_add_le _ _).trans (add_le_add (by split_ifs <;> simp) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_add_le _ _)))
  rw [mul_sum]
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  rw [sum_add_distrib, sum_comm]
  refine add_le_add ?_ ?_
  · rw [sum_ite_eq']; split_ifs <;> simp
  · have h3 (i : Fin 3) : ∑ x ∈ box n, (|G (x + Pi.single i 1)| + |G (x + -Pi.single i 1)|) ≤ 2 * ∑ x ∈ box (n + 1), |G x| := by
      rw [sum_add_distrib, two_mul]
      exact add_le_add (sum_box_shift (g := fun x => |G x|) (fun _ => abs_nonneg _) n (abs_single_le i))
        (sum_box_shift (g := fun x => |G x|) (fun _ => abs_nonneg _) n fun k => by rw [Pi.neg_apply, abs_neg]; exact abs_single_le i k)
    refine (sum_le_sum fun i _ => h3 i).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- A bounded solution of `(-Δ+s)G = δ₀` is summable. -/
private theorem summable_of_equation {s M : ℝ} (hs : 0 < s) {G : Site → ℝ} (hM : ∀ x, |G x| ≤ M)
    (hG : ∀ x, stepOp (fun i : Fin 3 => (Pi.single i 1 : Site)) s G x = if x = 0 then 1 else 0) : Summable G := by
  set S : ℕ → ℝ := fun n => ∑ x ∈ box n, |G x| with hS
  set r : ℝ := 6 / (s + 6) with hr
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hstep (n : ℕ) : S n - s⁻¹ ≤ r * (S (n + 1) - s⁻¹) := by
    have h := sum_box_step hs hG n
    have e : r * (S (n + 1) - s⁻¹) = (6 * S (n + 1) - 6 * s⁻¹) / (s + 6) := by rw [hr]; ring
    rw [e, le_div_iff₀ (by positivity)]
    have : s⁻¹ * s = 1 := inv_mul_cancel₀ hs.ne'
    linarith
  have hiter (n k : ℕ) : S n - s⁻¹ ≤ r ^ k * (S (n + k) - s⁻¹) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hstep (n + k)) (by positivity)
  have hpoly (n k : ℕ) : S (n + k) ≤ M * (2 * n + 2) ^ 3 * ((k + 1 : ℕ) : ℝ) ^ 3 := by
    calc S (n + k) ≤ ∑ _x ∈ box (n + k), M := sum_le_sum fun x _ => hM x
      _ = M * (2 * (n + k : ℕ) + 1) ^ 3 := by rw [sum_const, nsmul_eq_mul, card_box, mul_comm]
      _ ≤ M * ((2 * n + 2) * ((k + 1 : ℕ) : ℝ)) ^ 3 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 3) hM0
          have : (0 : ℝ) ≤ n * k := by positivity
          push_cast
          nlinarith
      _ = _ := by ring
  have hbound (n : ℕ) : S n ≤ s⁻¹ := by
    have ht : Filter.Tendsto (fun k : ℕ => M * (2 * n + 2) ^ 3 * r⁻¹ * (((k + 1 : ℕ) : ℝ) ^ 3 * r ^ (k + 1))) Filter.atTop (nhds 0) := by
      have h := (tendsto_pow_const_mul_const_pow_of_lt_one 3 hr0.le hr1).comp (Filter.tendsto_add_atTop_nat 1)
      simpa using h.const_mul (M * (2 * n + 2) ^ 3 * r⁻¹)
    refine sub_nonpos.mp (ge_of_tendsto' ht fun k => (hiter n k).trans ?_)
    have h1 : S (n + k) - s⁻¹ ≤ M * (2 * n + 2) ^ 3 * ((k + 1 : ℕ) : ℝ) ^ 3 := (sub_le_self _ (inv_pos.mpr hs).le).trans (hpoly n k)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    rw [pow_succ r k]
    field_simp
  refine Summable.of_abs (summable_of_sum_le (c := s⁻¹) (fun _ => abs_nonneg _) fun T => ?_)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t := box (∑ x ∈ T, ∑ k, (x k).natAbs)) (fun x hx => ?_) fun _ _ _ => abs_nonneg _) (hbound _)
  rw [mem_box]
  intro k
  have h1 : (x k).natAbs ≤ ∑ k, (x k).natAbs := single_le_sum (f := fun k => (x k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ k)
  have h2 : ∑ k, (x k).natAbs ≤ ∑ x ∈ T, ∑ k, (x k).natAbs := single_le_sum (f := fun x : Site => ∑ k, (x k).natAbs) (fun _ _ => Nat.zero_le _) hx
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h1.trans h2

theorem summable_latticeResolvent {s : ℝ} (hs : 0 < s) : Summable (latticeResolvent s) := by
  obtain ⟨M, hM⟩ := latticeResolvent_bounded hs
  exact summable_of_equation hs hM (stepOp_latticeResolvent hs)

end Phi44Eps.Proofs.ResolventReflection
