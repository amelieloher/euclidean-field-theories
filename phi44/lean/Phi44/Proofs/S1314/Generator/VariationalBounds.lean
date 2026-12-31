module

public import Phi44.Proofs.S1314.Generator.VariationalEquations
public import Phi44.Proofs.S1314.Generator.VariationEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Uniform first variation and polynomial second variation bounds for a forced flow. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Phi44.Proofs.Generator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {T : ℝ} (hT : 0 ≤ T)

private theorem path_energy (d b : C(Icc (0 : ℝ) T, E)) (u : E)
    {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (he : ∀ s : Icc (0 : ℝ) T, d s = u + ∫ r in (0 : ℝ)..(s : ℝ), b (projIcc 0 T hT r))
    (hinner : ∀ s, ⟪d s, b s⟫_ℝ ≤ K * ‖d s‖ ^ 2 + M * ‖d s‖)
    (s : Icc (0 : ℝ) T) :
    ‖d s‖ ≤ Real.exp ((2 * K + 1) * T / 2) * (‖u‖ + Real.sqrt T * M) := by
  let v (r : ℝ) := b (projIcc 0 T hT r)
  have hv : Continuous v := b.continuous.comp continuous_projIcc
  let D (t : ℝ) := u + ∫ r in (0 : ℝ)..t, v r
  have hd (t : ℝ) (ht : t ∈ Icc 0 (s : ℝ)) :
      HasDerivWithinAt D (v t) (Icc 0 (s : ℝ)) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable (μ := volume) 0 t)
      hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).const_add u).hasDerivWithinAt
  have hi (t : ℝ) (ht : t ∈ Ioo 0 (s : ℝ)) :
      ⟪D t, v t⟫_ℝ ≤ K * ‖D t‖ ^ 2 + M * ‖D t‖ := by
    let r : Icc (0 : ℝ) T := ⟨t, ht.1.le, ht.2.le.trans s.2.2⟩
    change ⟪D t, b (projIcc 0 T hT t)⟫_ℝ ≤ _
    rw [projIcc_of_mem hT r.property, ← show d r = D t from he r]
    exact hinner r
  have hs := forced_variation_norm_sq s.2.1 hK hd hi
  rw [← show d s = D s from he s, show D 0 = u by simp [D]] at hs
  have hex : Real.exp ((2 * K + 1) * (s : ℝ)) ≤ Real.exp ((2 * K + 1) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left s.2.2 (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  have hnon : 0 ≤ ‖u‖ ^ 2 + (s : ℝ) * M ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg s.2.1 (sq_nonneg _))
  have hsum : ‖u‖ ^ 2 + (s : ℝ) * M ^ 2 ≤ (‖u‖ + Real.sqrt T * M) ^ 2 := by
    calc
      ‖u‖ ^ 2 + (s : ℝ) * M ^ 2 ≤ ‖u‖ ^ 2 + T * M ^ 2 :=
        add_le_add_right (mul_le_mul_of_nonneg_right s.2.2 (sq_nonneg _)) _
      _ = ‖u‖ ^ 2 + (Real.sqrt T * M) ^ 2 := by rw [mul_pow, Real.sq_sqrt hT]
      _ ≤ (‖u‖ + Real.sqrt T * M) ^ 2 := by
        nlinarith only [mul_nonneg (norm_nonneg u) (mul_nonneg (Real.sqrt_nonneg T) hM)]
  refine hs.trans ((mul_le_mul hex hsum hnon (Real.exp_nonneg _)).trans_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

omit [CompleteSpace E] in
private theorem drift_one_sided {b : E → E} (hb : Differentiable ℝ b)
    {K : ℝ} (hK : ∀ p q, ⟪q, fderiv ℝ b p q⟫_ℝ ≤ K * ‖q‖ ^ 2)
    (x y : E) : ⟪x - y, b x - b y⟫_ℝ ≤ K * ‖x - y‖ ^ 2 := by
  let z := x - y
  let k := K * ‖z‖ ^ 2
  let p (r : ℝ) := y + r • z
  let f (r : ℝ) := k * r - ⟪z, b (p r)⟫_ℝ
  have hd (r : ℝ) : HasDerivAt f (k - ⟪z, fderiv ℝ b (p r) z⟫_ℝ) r := by
    have hp : HasDerivAt p z r := by
      simpa only [p, id_eq, one_smul] using ((hasDerivAt_id r).smul_const z).const_add y
    have hc := (hb (p r)).hasFDerivAt.comp_hasDerivAt r hp
    have hi := ((innerSL ℝ z).hasFDerivAt.comp_hasDerivAt r hc)
    exact ((hasDerivAt_id r).const_mul k).sub hi |>.congr_deriv (by rw [mul_one]; rfl)
  have hm : Monotone f := monotone_of_deriv_nonneg
    (fun r => (hd r).differentiableAt) fun r => by
      rw [(hd r).deriv, sub_nonneg]
      exact hK (p r) z
  have H := hm (show (0 : ℝ) ≤ 1 by norm_num)
  have h₀ : p 0 = y := by simp [p]
  have h₁ : p 1 = x := by dsimp [p, z]; rw [one_smul]; abel
  change k * 0 - ⟪z, b (p 0)⟫_ℝ ≤ k * 1 - ⟪z, b (p 1)⟫_ℝ at H
  rw [h₀, h₁, mul_zero, mul_one] at H
  rw [inner_sub_right]
  linarith only [H]

/-- Subtracting the continuous forcing leaves an ordinary differential equation.
The one-sided drift estimate bounds its solution by the drift of the forcing. -/
public theorem forced_path_bound {b : E → E} (hb : Differentiable ℝ b)
    (W Y : C(Icc (0 : ℝ) T, E)) (x : E)
    (he : ∀ s : Icc (0 : ℝ) T, Y s = x + W s +
      ∫ r in (0 : ℝ)..(s : ℝ), b (Y (projIcc 0 T hT r)))
    {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hK' : ∀ p q, ⟪q, fderiv ℝ b p q⟫_ℝ ≤ K * ‖q‖ ^ 2)
    (hM' : ∀ s, ‖b (W s)‖ ≤ M) :
    ‖Y‖ ≤ ‖W‖ + Real.exp ((2 * K + 1) * T / 2) * (‖x‖ + Real.sqrt T * M) := by
  let d := Y - W
  let H : C(Icc (0 : ℝ) T, E) := ⟨b ∘ Y, hb.continuous.comp Y.continuous⟩
  have he' (s : Icc (0 : ℝ) T) : d s = x + ∫ r in (0 : ℝ)..(s : ℝ), H (projIcc 0 T hT r) := by
    change Y s - W s = x + ∫ r in (0 : ℝ)..(s : ℝ), b (Y (projIcc 0 T hT r))
    rw [he s]
    abel
  have hi (s : Icc (0 : ℝ) T) : ⟪d s, H s⟫_ℝ ≤ K * ‖d s‖ ^ 2 + M * ‖d s‖ := by
    change ⟪d s, b (Y s)⟫_ℝ ≤ _
    rw [show b (Y s) = (b (Y s) - b (W s)) + b (W s) by abel, inner_add_right]
    refine add_le_add (drift_one_sided hb hK' (Y s) (W s)) ?_
    exact (real_inner_le_norm _ _).trans (by rw [mul_comm]; gcongr; exact hM' s)
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro s
  rw [show Y s = W s + d s by change Y s = W s + (Y s - W s); abel]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousMap.norm_coe_le_norm W s)
    (path_energy hT d H x hK hM he' hi s))

/-- A cubic growth bound for the drift gives a cubic bound in the forcing norm. -/
public theorem forced_path_cubic_bound {b : E → E} (hb : Differentiable ℝ b)
    (W Y : C(Icc (0 : ℝ) T, E)) (x : E)
    (he : ∀ s : Icc (0 : ℝ) T, Y s = x + W s +
      ∫ r in (0 : ℝ)..(s : ℝ), b (Y (projIcc 0 T hT r)))
    {K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hK' : ∀ p q, ⟪q, fderiv ℝ b p q⟫_ℝ ≤ K * ‖q‖ ^ 2)
    (hA' : ∀ s, ‖b s‖ ≤ K * ‖s‖ + A * ‖s‖ ^ 3) :
    ‖Y‖ ≤ (1 + Real.exp ((2 * K + 1) * T / 2) * (1 + Real.sqrt T * (K + A))) *
      (1 + ‖x‖ + ‖W‖ ^ 3) := by
  let R := 1 + ‖x‖ + ‖W‖ ^ 3
  have hw : ‖W‖ ≤ 1 + ‖W‖ ^ 3 := by
    rcases le_total ‖W‖ 1 with h | h
    · exact h.trans (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _))
    · have h' : (1 : ℝ) ≤ ‖W‖ ^ 2 := by
        simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h 2
      have hh := mul_le_mul_of_nonneg_left h' (norm_nonneg W)
      linarith only [show ‖W‖ ≤ ‖W‖ ^ 3 by convert hh using 1 <;> ring]
  have hR₁ : ‖W‖ ≤ R := hw.trans (by dsimp only [R]; linarith only [norm_nonneg x])
  have hR₂ : ‖x‖ ≤ R := by
    dsimp only [R]
    linarith only [pow_nonneg (norm_nonneg W) 3]
  have hR₃ : ‖W‖ ^ 3 ≤ R := le_add_of_nonneg_left (by positivity)
  have hN : 0 ≤ (K + A) * R := by positivity
  have hN' (s : Icc (0 : ℝ) T) : ‖b (W s)‖ ≤ (K + A) * R := by
    rw [add_mul]
    have hs := ContinuousMap.norm_coe_le_norm W s
    exact (hA' _).trans (add_le_add (mul_le_mul_of_nonneg_left (hs.trans hR₁) hK)
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hs 3).trans hR₃) hA))
  refine (forced_path_bound hT hb W Y x he hK hN hK' hN').trans ?_
  calc
    _ ≤ R + Real.exp ((2 * K + 1) * T / 2) * (R + Real.sqrt T * ((K + A) * R)) := by gcongr
    _ = _ := by ring

/-- Under a one-sided bound on the derivative of the drift, the first variation has
an operator bound independent of the forcing and the initial state. -/
public theorem first_variation_bound {B : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)}
    {b : E → E} {Y : E → C(Icc (0 : ℝ) T, E)}
    (hB : ContDiff ℝ ∞ B) (hb : ContDiff ℝ ∞ b) (hY : ContDiff ℝ ∞ Y)
    (W : C(Icc (0 : ℝ) T, E))
    (hB₁ : ∀ p q t, fderiv ℝ B p q t = fderiv ℝ b (p t) (q t))
    (he : ∀ x (s : Icc (0 : ℝ) T), Y x s = x + W s +
      ∫ r in (0 : ℝ)..(s : ℝ), B (Y x) (projIcc 0 T hT r))
    {K : ℝ} (hK : 0 ≤ K)
    (hK' : ∀ p q, ⟪q, fderiv ℝ b p q⟫_ℝ ≤ K * ‖q‖ ^ 2)
    (x u : E) (s : Icc (0 : ℝ) T) :
    ‖fderiv ℝ Y x u s‖ ≤ Real.exp ((2 * K + 1) * T / 2) * ‖u‖ := by
  let d := fderiv ℝ Y x u
  let z : C(Icc (0 : ℝ) T, E) := ⟨fun r => fderiv ℝ b (Y x r) (d r),
    ((hb.continuous_fderiv (by simp)).comp (Y x).continuous).clm_apply d.continuous⟩
  have hi (r : Icc (0 : ℝ) T) :
      ⟪d r, z r⟫_ℝ ≤ K * ‖d r‖ ^ 2 + (0 : ℝ) * ‖d r‖ := by
    rw [zero_mul, add_zero]
    exact hK' (Y x r) (d r)
  simpa only [mul_zero, add_zero] using path_energy hT d z u hK le_rfl
    (first_variation_integral hT hB hY W hB₁ he x u) hi s

/-- The second variation grows at most linearly in a bound for the second
derivative of the drift along the trajectory. -/
public theorem second_variation_bound {B : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)}
    {b : E → E} {Y : E → C(Icc (0 : ℝ) T, E)}
    (hB : ContDiff ℝ ∞ B) (hb : ContDiff ℝ ∞ b) (hY : ContDiff ℝ ∞ Y)
    (W : C(Icc (0 : ℝ) T, E))
    (hB₁ : ∀ p q t, fderiv ℝ B p q t = fderiv ℝ b (p t) (q t))
    (he : ∀ x (s : Icc (0 : ℝ) T), Y x s = x + W s +
      ∫ r in (0 : ℝ)..(s : ℝ), B (Y x) (projIcc 0 T hT r))
    {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hK' : ∀ p q, ⟪q, fderiv ℝ b p q⟫_ℝ ≤ K * ‖q‖ ^ 2)
    (x u v : E)
    (hM' : ∀ r : Icc (0 : ℝ) T, ‖fderiv ℝ (fderiv ℝ b) (Y x r)‖ ≤ M)
    (s : Icc (0 : ℝ) T) :
    ‖fderiv ℝ (fun y => fderiv ℝ Y y u) x v s‖ ≤
      Real.exp ((2 * K + 1) * T / 2) ^ 3 * Real.sqrt T * M * ‖u‖ * ‖v‖ := by
  let q := fderiv ℝ Y x u
  let p := fderiv ℝ Y x v
  let d := fderiv ℝ (fun y => fderiv ℝ Y y u) x v
  let a : C(Icc (0 : ℝ) T, E) :=
    ⟨fun r => fderiv ℝ (fderiv ℝ b) (Y x r) (p r) (q r),
      ((((hb.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)).comp
        (Y x).continuous).clm_apply p.continuous).clm_apply q.continuous⟩
  let b₁ : C(Icc (0 : ℝ) T, E) :=
    ⟨fun r => fderiv ℝ b (Y x r) (d r),
      ((hb.continuous_fderiv (by simp)).comp (Y x).continuous).clm_apply d.continuous⟩
  let C := Real.exp ((2 * K + 1) * T / 2)
  let N := M * (C * ‖v‖) * (C * ‖u‖)
  have hN : 0 ≤ N := by dsimp [N, C]; positivity
  have hbound (r : Icc (0 : ℝ) T) : ‖a r‖ ≤ N := by
    change ‖fderiv ℝ (fderiv ℝ b) (Y x r) (p r) (q r)‖ ≤ _
    refine ((fderiv ℝ (fderiv ℝ b) (Y x r) (p r)).le_opNorm _).trans ?_
    have hp := first_variation_bound hT hB hb hY W hB₁ he hK hK' x v r
    have hq := first_variation_bound hT hB hb hY W hB₁ he hK hK' x u r
    have h₁ := ((fderiv ℝ (fderiv ℝ b) (Y x r)).le_opNorm (p r)).trans
      (mul_le_mul (hM' r) hp (norm_nonneg _) hM)
    exact mul_le_mul h₁ hq (norm_nonneg _) (by dsimp [C]; positivity)
  have hi (r : Icc (0 : ℝ) T) :
      ⟪d r, (a + b₁) r⟫_ℝ ≤ K * ‖d r‖ ^ 2 + N * ‖d r‖ := by
    rw [ContinuousMap.add_apply, inner_add_right, add_comm (K * _)]
    apply add_le_add
    · exact (real_inner_le_norm _ _).trans (by rw [mul_comm]; gcongr; exact hbound r)
    · exact hK' (Y x r) (d r)
  have h := path_energy hT d (a + b₁) (0 : E) hK hN
    (fun r => by
      rw [zero_add]
      exact second_variation_integral hT hB hb hY W hB₁ he x u v r) hi s
  refine h.trans_eq ?_
  simp only [norm_zero, zero_add]
  change C * (Real.sqrt T * N) = _
  unfold N
  ring

end Phi44.Proofs.Generator
