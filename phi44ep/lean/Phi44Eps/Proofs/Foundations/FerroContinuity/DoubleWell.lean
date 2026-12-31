module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral

/-!
# Concentration in a double well

Paper `paper/phi44eps.tex`, lines 1041–1043: the weight of one spin is a multiple of `exp(-γ(s² - β)²/4)`; as `γ → ∞` and `β → b > 0`, "the spins concentrate at `±√b` with equal
weights". The proof compares exponents and needs no change of variables: away from `s² = b` the weight is at most `exp(-(γ-1)κ)` times a fixed integrable function, and its
integral is at least `m exp(-γκ')` with `κ' < κ`.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.FerroContinuity

/-- The weight `exp(-γ(s² - β)²/4)`. -/
@[expose] noncomputable def wellWeight (γ β s : ℝ) : ℝ := Real.exp (-(γ / 4 * (s ^ 2 - β) ^ 2))

/-- `exp(Ks² - as⁴)` is integrable for `a > 0`. -/
theorem integrable_exp_quartic {a : ℝ} (ha : 0 < a) (K : ℝ) : Integrable fun s : ℝ => Real.exp (K * s ^ 2 - a * s ^ 4) := by
  refine ((integrable_exp_neg_mul_sq one_pos).const_mul (Real.exp ((K + 1) ^ 2 / (4 * a)))).mono' (by fun_prop) (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add, Real.exp_le_exp]
  have h : 0 ≤ (2 * a * s ^ 2 - (K + 1)) ^ 2 / (4 * a) := by positivity
  have e : (2 * a * s ^ 2 - (K + 1)) ^ 2 / (4 * a) = a * s ^ 4 - (K + 1) * s ^ 2 + (K + 1) ^ 2 / (4 * a) := by
    field_simp
    ring
  linarith

/-- Continuous functions with a Gaussian bound are integrable against `exp(Ks² - as⁴)`. -/
theorem integrable_mul_exp_quartic {F : ℝ → ℝ} (hF : Continuous F) {C : ℝ} (hC : ∀ s, |F s| ≤ C * Real.exp (C * s ^ 2)) {a : ℝ} (ha : 0 < a) (K : ℝ) :
    Integrable fun s : ℝ => F s * Real.exp (K * s ^ 2 - a * s ^ 4) := by
  refine ((integrable_exp_quartic ha (C + K)).const_mul C).mono' (by fun_prop) (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  refine (mul_le_mul_of_nonneg_right (hC s) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

theorem wellWeight_eq (γ β s : ℝ) : wellWeight γ β s = Real.exp (-(γ / 4 * β ^ 2)) * Real.exp (γ * β / 2 * s ^ 2 - γ / 4 * s ^ 4) := by
  rw [wellWeight, ← Real.exp_add]
  ring_nf

theorem integrable_mul_wellWeight {F : ℝ → ℝ} (hF : Continuous F) {C : ℝ} (hC : ∀ s, |F s| ≤ C * Real.exp (C * s ^ 2)) {γ : ℝ} (hγ : 0 < γ) (β : ℝ) :
    Integrable fun s => F s * wellWeight γ β s := by
  refine ((integrable_mul_exp_quartic hF hC (by positivity : 0 < γ / 4) (γ * β / 2)).const_mul (Real.exp (-(γ / 4 * β ^ 2)))).congr (ae_of_all _ fun s => ?_)
  simp only [wellWeight_eq]
  ring

theorem integrable_wellWeight {γ : ℝ} (hγ : 0 < γ) (β : ℝ) : Integrable (wellWeight γ β) := by
  simpa using integrable_mul_wellWeight (F := fun _ => 1) (C := 1) continuous_const (fun s => by simpa using sq_nonneg s) hγ β

/-- The integral of the weight is at least `m exp(-γη²)`. -/
private theorem exists_lower_bound {b η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    ∃ m : ℝ, 0 < m ∧ ∀ γ β : ℝ, 0 < γ → |β - b| ≤ η → m * Real.exp (-(γ * η ^ 2)) ≤ ∫ s, wellWeight γ β s := by
  have hc : ContinuousAt (fun s : ℝ => s ^ 2) (√b) := by fun_prop
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 hc η hη
  refine ⟨2 * r, by positivity, fun γ β hγ hβ => ?_⟩
  have h1 : ∀ s ∈ Metric.ball (√b) r, Real.exp (-(γ * η ^ 2)) ≤ wellWeight γ β s := fun s hs => by
    have h2 := hball (Metric.mem_ball.1 hs)
    rw [Real.sq_sqrt hb.le, Real.dist_eq] at h2
    have h3 : |s ^ 2 - β| ≤ 2 * η := by
      have := abs_sub_le (s ^ 2) b β
      rw [abs_sub_comm b β] at this
      linarith
    have h4 : (s ^ 2 - β) ^ 2 ≤ (2 * η) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h3).1]) (abs_le.1 h3).2
    rw [wellWeight, Real.exp_le_exp]
    nlinarith
  have hi := integrable_wellWeight hγ β
  have h5 := setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne h1 hi.integrableOn
  rw [Real.volume_real_ball hr.le, mul_comm] at h5
  exact h5.trans (setIntegral_le_integral hi (ae_of_all _ fun s => (Real.exp_pos _).le))

/-- As `γ → ∞` and `β → b > 0`, the normalised weight `exp(-γ(s² - β)²/4)` converges to equal masses at `±√b`, against continuous functions with a Gaussian bound (line 1043). -/
theorem tendsto_wellWeight {F : ℝ → ℝ} (hF : Continuous F) {C : ℝ} (hC : ∀ s, |F s| ≤ C * Real.exp (C * s ^ 2)) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun p : ℝ × ℝ => (∫ s, F s * wellWeight p.1 p.2 s) / ∫ s, wellWeight p.1 p.2 s) (atTop ×ˢ 𝓝 b) (𝓝 ((F (√b) + F (-√b)) / 2)) := by
  set T := (F (√b) + F (-√b)) / 2 with hT
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  -- the even part of `F`
  let E : ℝ → ℝ := fun s => (F s + F (-s)) / 2
  have hEc : Continuous E := by fun_prop
  have hEb : ∀ s, |E s| ≤ C * Real.exp (C * s ^ 2) := fun s => by
    have h1 := hC s
    have h2 := hC (-s)
    rw [neg_sq] at h2
    have h3 := abs_add_le (F s) (F (-s))
    simp only [E, abs_div, abs_two]
    linarith
  have hEabs : ∀ s, E (√(s ^ 2)) = E s := fun s => by
    rw [Real.sqrt_sq_eq_abs]
    rcases abs_choice s with h | h
    · rw [h]
    · rw [h]
      simp only [E, neg_neg]
      ring
  set D := C + |T| with hD
  have hD0 : 0 ≤ D := by positivity
  have hDb : ∀ s, |E s - T| ≤ D * Real.exp (D * s ^ 2) := fun s => by
    have h1 : C * Real.exp (C * s ^ 2) ≤ C * Real.exp (D * s ^ 2) := by
      have : C ≤ D := by linarith [abs_nonneg T]
      gcongr
    have h2 : |T| ≤ |T| * Real.exp (D * s ^ 2) := le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
    have h3 := abs_sub (E s) T
    rw [hD, add_mul, ← hD]
    linarith [hEb s]
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- `E` is close to `T` where `s²` is close to `b`
  have hcont : ContinuousAt (fun t : ℝ => E (√t)) b := by fun_prop
  obtain ⟨δ, hδ, hδE⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (by positivity)
  have hnear : ∀ s : ℝ, |s ^ 2 - b| < δ → |E s - T| ≤ ε / 2 := fun s hs => by
    have := hδE (show dist (s ^ 2) b < δ from hs)
    rw [Real.dist_eq, hEabs] at this
    exact this.le
  obtain ⟨m, hm, hmle⟩ := exists_lower_bound hb (by positivity : 0 < δ / 8)
  set B := Real.exp ((b + δ) ^ 2 / 4) with hB
  let G : ℝ → ℝ := fun s => D * B * Real.exp (D * s ^ 2 - 1 / 8 * s ^ 4)
  have hGi : Integrable G := (integrable_exp_quartic (by norm_num) D).const_mul _
  have hG0 : ∀ s, 0 ≤ G s := fun s => by positivity
  set I := ∫ s, G s with hI
  set κ := 49 * δ ^ 2 / 256 with hκ
  -- the bound for the tail tends to zero
  have hlim : Tendsto (fun γ : ℝ => I / m * Real.exp κ * Real.exp (-(45 * δ ^ 2 / 256 * γ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun γ : ℝ => 45 * δ ^ 2 / 256 * γ) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (I / m * Real.exp κ)
  have hev1 : ∀ᶠ γ : ℝ in atTop, 1 ≤ γ ∧ I / m * Real.exp κ * Real.exp (-(45 * δ ^ 2 / 256 * γ)) < ε / 2 :=
    (eventually_ge_atTop 1).and (hlim.eventually_lt_const (by positivity))
  have hev2 : ∀ᶠ β : ℝ in 𝓝 b, |β - b| ≤ δ / 8 := Metric.closedBall_mem_nhds b (by positivity)
  filter_upwards [hev1.prod_mk hev2] with ⟨γ, β⟩ ⟨⟨hγ1, hγ2⟩, hβ⟩
  simp only at hγ1 hγ2 hβ ⊢
  have hγ : 0 < γ := by linarith
  have hZ : m * Real.exp (-(γ * (δ / 8) ^ 2)) ≤ ∫ s, wellWeight γ β s := hmle γ β hγ hβ
  have hZ0 : 0 < ∫ s, wellWeight γ β s := lt_of_lt_of_le (by positivity) hZ
  have hWi := integrable_wellWeight hγ β
  -- the pointwise bound
  have hpt : ∀ s, |(E s - T) * wellWeight γ β s| ≤ ε / 2 * wellWeight γ β s + Real.exp (-((γ - 1) * κ)) * G s := fun s => by
    have hw : 0 < wellWeight γ β s := Real.exp_pos _
    rw [abs_mul, abs_of_pos hw]
    rcases lt_or_ge |s ^ 2 - b| δ with hs | hs
    · have := mul_le_mul_of_nonneg_right (hnear s hs) hw.le
      have := mul_nonneg (Real.exp_pos (-((γ - 1) * κ))).le (hG0 s)
      linarith
    · have h1 : 7 * δ / 8 ≤ |s ^ 2 - β| := by
        have := abs_sub_le (s ^ 2) β b
        linarith
      have h2 : (7 * δ / 8) ^ 2 ≤ (s ^ 2 - β) ^ 2 := by
        rw [← sq_abs (s ^ 2 - β)]
        exact pow_le_pow_left₀ (by positivity) h1 2
      have hβ2 : β ^ 2 ≤ (b + δ) ^ 2 := by
        obtain ⟨h3, h4⟩ := abs_le.1 hβ
        exact sq_le_sq' (by linarith) (by linarith)
      have h5 : wellWeight γ β s ≤ Real.exp (-((γ - 1) * κ)) * (B * Real.exp (-(1 / 8 * s ^ 4))) := by
        rw [hB, wellWeight, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hκ]
        have h6 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ (γ - 1) / 4)
        have h7 : s ^ 4 / 2 - β ^ 2 ≤ (s ^ 2 - β) ^ 2 := by nlinarith [sq_nonneg (s ^ 2 - 2 * β)]
        nlinarith
      have h8 : |E s - T| * wellWeight γ β s ≤ D * Real.exp (D * s ^ 2) * (Real.exp (-((γ - 1) * κ)) * (B * Real.exp (-(1 / 8 * s ^ 4)))) :=
        mul_le_mul (hDb s) h5 hw.le (by positivity)
      have h9 : D * Real.exp (D * s ^ 2) * (Real.exp (-((γ - 1) * κ)) * (B * Real.exp (-(1 / 8 * s ^ 4)))) = Real.exp (-((γ - 1) * κ)) * G s := by
        simp only [G, sub_eq_add_neg, Real.exp_add]
        ring
      have : 0 ≤ ε / 2 * wellWeight γ β s := by positivity
      linarith
  -- only the even part of `F` counts
  have hFi := integrable_mul_wellWeight hF hC hγ β
  have hodd : ∫ s, F (-s) * wellWeight γ β s = ∫ s, F s * wellWeight γ β s := by
    rw [← integral_neg_eq_self (fun s => F s * wellWeight γ β s)]
    simp only [wellWeight, neg_sq]
  have hFi' : Integrable fun s => F (-s) * wellWeight γ β s := by
    have := hFi.comp_neg
    simpa only [wellWeight, neg_sq] using this
  have heven : ∫ s, (E s - T) * wellWeight γ β s = (∫ s, F s * wellWeight γ β s) - T * ∫ s, wellWeight γ β s := by
    have e : (fun s => (E s - T) * wellWeight γ β s) =
        fun s => (1 / 2 * (F s * wellWeight γ β s) + 1 / 2 * (F (-s) * wellWeight γ β s)) - T * wellWeight γ β s := by
      ext s
      simp only [E]
      ring
    have h1 : Integrable fun s => 1 / 2 * (F s * wellWeight γ β s) + 1 / 2 * (F (-s) * wellWeight γ β s) := (hFi.const_mul _).add (hFi'.const_mul _)
    rw [e, integral_sub h1 (hWi.const_mul _), integral_add (hFi.const_mul _) (hFi'.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hodd]
    ring
  have hmain : |(∫ s, F s * wellWeight γ β s) - T * ∫ s, wellWeight γ β s| ≤ ε / 2 * (∫ s, wellWeight γ β s) + Real.exp (-((γ - 1) * κ)) * I := by
    have h1 : Integrable fun s => ε / 2 * wellWeight γ β s + Real.exp (-((γ - 1) * κ)) * G s := (hWi.const_mul _).add (hGi.const_mul _)
    rw [← heven, hI, ← integral_const_mul, ← integral_const_mul, ← integral_add (hWi.const_mul _) (hGi.const_mul _)]
    exact norm_integral_le_of_norm_le h1 (ae_of_all _ fun s => (Real.norm_eq_abs _).trans_le (hpt s))
  have hI0 : 0 ≤ I := integral_nonneg hG0
  have htail : Real.exp (-((γ - 1) * κ)) * I < ε / 2 * ∫ s, wellWeight γ β s := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hZ (by positivity))
    have h1 := mul_lt_mul_of_pos_right hγ2 (by positivity : 0 < m * Real.exp (-(γ * (δ / 8) ^ 2)))
    refine lt_of_eq_of_lt ?_ h1
    have h2 : -((γ - 1) * κ) = κ + -(45 * δ ^ 2 / 256 * γ) + -(γ * (δ / 8) ^ 2) := by
      rw [hκ]
      ring
    rw [h2, Real.exp_add, Real.exp_add]
    field_simp
  rw [Real.dist_eq, div_sub' hZ0.ne', abs_div, abs_of_pos hZ0, div_lt_iff₀ hZ0, mul_comm _ T]
  linarith

end Phi44Eps.Proofs.FerroContinuity
