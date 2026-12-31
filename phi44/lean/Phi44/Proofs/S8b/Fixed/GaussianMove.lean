module

public import Phi44.Defs.S8a.Growth
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Phi44.Proofs.S8b.Zstep.CouplingBounds
import Phi44.Proofs.S8b.Zstep.FieldDerivative
import Phi44.Proofs.S8b.Zstep.Remainder
import Mathlib.Analysis.Calculus.MeanValue

/-! # Comparing Gaussian averages of field derivatives (paper lines 2436–2441) -/

open MeasureTheory

namespace Phi44.Proofs.Fixed

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ} {r E : ℝ}

private theorem field_entry_move {k : ℕ} (hH : ContDiff ℝ (k + 1 : ℕ) H)
    (hE : 0 ≤ E) (hd : DerivBound r (k + 1) H E)
    (φ ψ : TorusField N) (xs : Fin k → TorusSite N) :
    |derivEntry k H ψ xs - derivEntry k H φ xs| ≤
      ∑ z : TorusSite N, ∑ y : TorusSite N, ∑ u : TorusSite N,
        E * Real.exp (-r * ∑ i, torusDist z (xs i)) *
          Real.exp (-r * torusDist z y) * Real.exp (-r * torusDist z u) *
          (|(ψ - φ) y| * (Real.exp |φ u| + Real.exp |ψ u|)) := by
  let v := ψ - φ
  let F (s : ℝ) := derivEntry k H (φ + s • v) xs
  let B := ∑ z : TorusSite N, ∑ y : TorusSite N, ∑ u : TorusSite N,
    E * Real.exp (-r * ∑ i, torusDist z (xs i)) *
      Real.exp (-r * torusDist z y) * Real.exp (-r * torusDist z u) *
      (|v y| * (Real.exp |φ u| + Real.exp |ψ u|))
  have hd' s := zstep_hasDerivAt_field_entry hH φ v xs s
  have hexp (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (u : TorusSite N) :
      Real.exp |(φ + s • v) u| ≤ Real.exp |φ u| + Real.exp |ψ u| := by
    have hh : (φ + s • v) u = (1 - s) * φ u + s * ψ u := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, Pi.sub_apply]
      ring
    rw [hh]
    have h₁ : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hn := (abs_add_le .. :
      |(1 - s) * φ u + s * ψ u| ≤ |(1 - s) * φ u| + |s * ψ u|)
    rw [abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonneg hs.1] at hn
    refine (Real.exp_le_exp.mpr hn).trans ?_
    have he := convexOn_exp.2 (Set.mem_univ (|φ u|)) (Set.mem_univ (|ψ u|)) h₁ hs.1
      (sub_add_cancel 1 s)
    refine he.trans ?_
    simp only [smul_eq_mul]
    exact add_le_add (mul_le_of_le_one_left (Real.exp_nonneg _) (by linarith [hs.1]))
      (mul_le_of_le_one_left (Real.exp_nonneg _) hs.2)
  have hb (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖∑ y, v y * derivEntry (k + 1) H (φ + s • v) (Fin.cons y xs)‖ ≤ B := by
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h₁ : ∑ y, |v y * derivEntry (k + 1) H (φ + s • v) (Fin.cons y xs)| ≤
        ∑ y, |v y| * (E * envGrowth r 1 (Fin.cons y xs) (φ + s • v)) := by
      exact Finset.sum_le_sum fun y _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hd _ _) (abs_nonneg _)
    refine h₁.trans ?_
    dsimp only [B, envGrowth]
    simp only [Pi.one_apply, one_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      mul_add, Real.exp_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro z _
    apply Finset.sum_le_sum
    intro y _
    apply Finset.sum_le_sum
    intro u _
    have h := mul_le_mul_of_nonneg_left (hexp s hs u)
      (show 0 ≤ E * Real.exp (-r * ∑ i, torusDist z (xs i)) *
        Real.exp (-r * torusDist z y) * Real.exp (-r * torusDist z u) * |v y| by positivity)
    simp only [Finset.mul_sum] at h
    linarith only [h]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd' s).hasDerivWithinAt) hb (convex_Icc (0 : ℝ) 1)
    (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  change ‖F 1 - F 0‖ ≤ B * ‖(1 : ℝ) - 0‖ at h
  have hpath : φ + v = ψ := by simp [v]
  simpa only [F, Real.norm_eq_abs, sub_zero, abs_one, mul_one, one_smul, zero_smul, add_zero, hpath] using h

/-- Uniform second moments of the increments, and exponential moments at the
endpoints give a local bound for the difference of mean field derivatives. -/
public theorem coupled_entry_move
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → TorusField N} (hX : Measurable X) (hY : Measurable Y)
    {d V B : ℝ} (hd : 0 < d) (hr : 0 < r) (hE : 0 ≤ E) (hVB : 0 ≤ V + B)
    (hinc : ∀ y, Integrable (fun ω => (Y ω y - X ω y) ^ 2) μ ∧
      (∫ ω, (Y ω y - X ω y) ^ 2 ∂μ) ≤ V * d ^ 2)
    (hExpX : ∀ u, Integrable (fun ω => Real.exp (2 * |X ω u|)) μ ∧
      (∫ ω, Real.exp (2 * |X ω u|) ∂μ) ≤ B)
    (hExpY : ∀ u, Integrable (fun ω => Real.exp (2 * |Y ω u|)) μ ∧
      (∫ ω, Real.exp (2 * |Y ω u|) ∂μ) ≤ B)
    {k : ℕ} (hH : ContDiff ℝ (k + 1 : ℕ) H) (hD : DerivBound r (k + 1) H E)
    (xs : Fin k → TorusSite N)
    (hiX : Integrable (fun ω => derivEntry k H (X ω) xs) μ)
    (hiY : Integrable (fun ω => derivEntry k H (Y ω) xs) μ) :
    |(∫ ω, derivEntry k H (Y ω) xs ∂μ) - ∫ ω, derivEntry k H (X ω) xs ∂μ| ≤
      E * d * (V + B) * ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 2 * env r 1 xs := by
  let W := (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4
  let a (z : TorusSite N) := Real.exp (-r * ∑ i, torusDist z (xs i))
  let w (z u : TorusSite N) := Real.exp (-r * torusDist z u)
  let F (p u : TorusSite N) (ω : Ω) :=
    |Y ω p - X ω p| * (Real.exp |X ω u| + Real.exp |Y ω u|)
  have hi (p u : TorusSite N) : Integrable (F p u) μ ∧ (∫ ω, F p u ω ∂μ) ≤ d * (V + B) := by
    have hmX : Measurable (fun ω => X ω u) := by fun_prop
    have hmY : Measurable (fun ω => Y ω u) := by fun_prop
    have hmD : Measurable (fun ω => Y ω p - X ω p) := by fun_prop
    obtain ⟨hIX, hBX⟩ := zstep_increment_exp_moment hd (hinc p).1 hmD.aestronglyMeasurable
      (hExpX u).1 hmX.aestronglyMeasurable (hinc p).2 (hExpX u).2
    obtain ⟨hIY, hBY⟩ := zstep_increment_exp_moment hd (hinc p).1 hmD.aestronglyMeasurable
      (hExpY u).1 hmY.aestronglyMeasurable (hinc p).2 (hExpY u).2
    simp only [F, mul_add]
    refine ⟨hIX.add hIY, ?_⟩
    rw [integral_add hIX hIY]
    linarith only [hBX, hBY]
  let P (z p u : TorusSite N) := E * a z * w z p * w z u
  let G (ω : Ω) := ∑ z, ∑ p, ∑ u, P z p u * F p u ω
  have hG : Integrable G μ :=
    integrable_finsetSum _ fun z _ => integrable_finsetSum _ fun p _ =>
      integrable_finsetSum _ fun u _ => (hi p u).1.const_mul _
  have hpoint ω : |derivEntry k H (Y ω) xs - derivEntry k H (X ω) xs| ≤ G ω :=
    field_entry_move hH hE hD (X ω) (Y ω) xs
  rw [← integral_sub hiY hiX]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hiY.sub hiX).abs hG hpoint).trans ?_)
  have heq : (∫ ω, G ω ∂μ) = ∑ z, ∑ p, ∑ u, P z p u * (∫ ω, F p u ω ∂μ) := by
    unfold G
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro z _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro p _
        rw [integral_finsetSum]
        · exact Finset.sum_congr rfl fun u _ => integral_const_mul _ _
        · exact fun u _ => (hi p u).1.const_mul _
      · exact fun p _ => integrable_finsetSum _ fun u _ => (hi p u).1.const_mul _
    · exact fun z _ => integrable_finsetSum _ fun p _ =>
        integrable_finsetSum _ fun u _ => (hi p u).1.const_mul _
  rw [heq]
  calc
    _ ≤ ∑ z, ∑ p, ∑ u, P z p u * (d * (V + B)) := by
      exact Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (hi p u).2 (by dsimp [P, a, w]; positivity)
    _ = ∑ z, E * a z * (∑ p, w z p) ^ 2 * (d * (V + B)) := by
      simp_rw [P, ← Finset.sum_mul, ← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.sum_mul, ← Finset.mul_sum, pow_two, mul_assoc]
    _ ≤ ∑ z, E * a z * W ^ 2 * (d * (V + B)) := by
      apply Finset.sum_le_sum
      intro z _
      have h := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
        (zstep_sum_exp_dist_le hr z) 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by dsimp [a]; positivity))
        (mul_nonneg hd.le hVB)
    _ = _ := by
      have hterm z : E * a z * W ^ 2 * (d * (V + B)) = (E * d * (V + B) * W ^ 2) * a z := by ring
      simp_rw [hterm, ← Finset.mul_sum]
      simp only [env, a, W, Pi.one_apply, one_mul]

end Phi44.Proofs.Fixed
