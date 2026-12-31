module

public import SigmaModel.Proofs.Bg.Oper.Insertion.Trace
public import SigmaModel.Proofs.Bg.Oper.Powers.SpectralPowers

/-! # Spectral monotonicity for two equal self-adjoint insertions (L7818, L7834)

Pair the terms with interchanged indices. The difference is a product of two
differences of nonnegative integer powers, also valid at eigenvalue zero.
-/

public section

open scoped InnerProductSpace

namespace SigmaModel.PointAxial

/-- The paired integer powers of two nonnegative numbers decrease up to the midpoint. -/
theorem paired_power_mono {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {t u v : ℕ} (huv : u ≤ v) (hv : 2 * v ≤ t) :
    x ^ (t - v) * y ^ v + y ^ (t - v) * x ^ v ≤
      x ^ (t - u) * y ^ u + y ^ (t - u) * x ^ u := by
  have he : x ^ (t - u) * y ^ u + y ^ (t - u) * x ^ u -
      (x ^ (t - v) * y ^ v + y ^ (t - v) * x ^ v) =
      (x * y) ^ u * (x ^ (v - u) - y ^ (v - u)) *
        (x ^ (t - u - v) - y ^ (t - u - v)) := by
    have ht₁ : t - u = u + (v - u) + (t - u - v) := by omega
    have ht₂ : t - v = u + (t - u - v) := by omega
    have ht₃ : v = u + (v - u) := by omega
    have hxv : x ^ v = x ^ u * x ^ (v - u) := (congrArg (x ^ ·) ht₃).trans (pow_add ..)
    have hyv : y ^ v = y ^ u * y ^ (v - u) := (congrArg (y ^ ·) ht₃).trans (pow_add ..)
    conv_lhs => rw [ht₁, ht₂]
    simp only [pow_add, mul_pow, hxv, hyv]
    ring
  apply sub_nonneg.mp
  rw [he]
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (mul_nonneg hx hy) _)
        (sub_nonpos.mpr (pow_le_pow_left₀ hx h _)))
      (sub_nonpos.mpr (pow_le_pow_left₀ hx h _))
  · exact mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hx hy) _)
      (sub_nonneg.mpr (pow_le_pow_left₀ hy h _)))
      (sub_nonneg.mpr (pow_le_pow_left₀ hy h _))


/-- Summing the paired inequality against nonnegative symmetric weights. -/
theorem weighted_power_sum_mono {ι : Type*} (ev : ι → ℝ) (c : ι × ι → ℝ)
    (he : ∀ i, 0 ≤ ev i) (hc : ∀ ij, 0 ≤ c ij)
    (hcs : ∀ ij : ι × ι, c (ij.2, ij.1) = c ij)
    {t u v : ℕ} (huv : u ≤ v) (hv : 2 * v ≤ t)
    (hsu : Summable (fun ij : ι × ι => ev ij.1 ^ (t - u) * ev ij.2 ^ u * c ij))
    (hsv : Summable (fun ij : ι × ι => ev ij.1 ^ (t - v) * ev ij.2 ^ v * c ij)) :
    (∑' ij : ι × ι, ev ij.1 ^ (t - v) * ev ij.2 ^ v * c ij) ≤
      ∑' ij : ι × ι, ev ij.1 ^ (t - u) * ev ij.2 ^ u * c ij := by
  let f (s : ℕ) (ij : ι × ι) := ev ij.1 ^ (t - s) * ev ij.2 ^ s * c ij
  let swap := Equiv.prodComm ι ι
  have hpair (s : ℕ) (hsum : Summable (f s)) :
      (∑' ij, (f s ij + f s (swap ij))) = 2 * ∑' ij, f s ij := by
    have hswap : Summable (fun ij => f s (swap ij)) := swap.summable_iff.mpr hsum
    rw [hsum.tsum_add hswap, swap.tsum_eq]
    ring
  have hle (ij : ι × ι) : f v ij + f v (swap ij) ≤ f u ij + f u (swap ij) := by
    simp only [f, swap, Equiv.prodComm_apply, Prod.swap, hcs ij]
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (paired_power_mono (he ij.1) (he ij.2) huv hv) (hc ij)
  have hvs : Summable (fun ij => f v (swap ij)) := swap.summable_iff.mpr hsv
  have hus : Summable (fun ij => f u (swap ij)) := swap.summable_iff.mpr hsu
  have h := Summable.tsum_le_tsum hle (hsv.add hvs) (hsu.add hus)
  change (∑' ij, (f v ij + f v (swap ij))) ≤ ∑' ij, (f u ij + f u (swap ij)) at h
  rw [hpair v hsv, hpair u hsu] at h
  exact le_of_mul_le_mul_left h (by norm_num : (0 : ℝ) < 2)

open Bg

private theorem trace_expansion {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A M : E →L[ℂ] E)
    (e : HilbertBasis ι ℂ E) (ev : ι → ℝ) (he : TraceClass.IsEigenbasis A e ev)
    (hs : Summable (fun i => ev i ^ 2)) (hM : M.adjoint = M)
    {a b : ℕ} (hab : 2 ≤ a + b) :
    let f := fun ij : ι × ι => ev ij.1 ^ a * ev ij.2 ^ b *
      Complex.normSq ⟪e ij.2, M (e ij.1)⟫_ℂ
    Summable f ∧ (traceInBasis e (A ^ a * M * A ^ b * M)).re = ∑' ij, f ij := by
  intro f
  obtain ⟨P, hP⟩ := TraceSpectralPowers.proof E A ι e ev he
  have hpow := (TracePowerLaws.proof E A ι e ev P he hP).1
  have htr := (TraceTwoInsertion.proof E A ι e ev P he hP hs
    a b M M (by positivity) (by positivity) (by exact_mod_cast hab)).2
  rw [hpow, hpow, hM] at htr
  have hterm (ij : ι × ι) :
      TraceClass.twoInsertion e ev a b M M ij = (f ij : ℂ) := by
    unfold TraceClass.twoInsertion f
    rw [Real.rpow_natCast, Real.rpow_natCast]
    simp only [Complex.ofReal_mul, Complex.star_def]
    rw [mul_assoc, mul_comm ((starRingEnd ℂ) _) _, Complex.mul_conj]
  rw [show TraceClass.twoInsertion e ev a b M M =
    (fun ij => (f ij : ℂ)) from funext hterm] at htr
  refine ⟨by simpa using Complex.reCLM.summable htr.1, ?_⟩
  rw [htr.2, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- The trace with two identical self-adjoint insertions decreases up to half a period. -/
theorem trace_twoInsertion_mono {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A M : E →L[ℂ] E)
    (e : HilbertBasis ι ℂ E) (ev : ι → ℝ) (he : TraceClass.IsEigenbasis A e ev)
    (hs : Summable (fun i => ev i ^ 2)) (hM : M.adjoint = M)
    {t u v : ℕ} (ht : 2 ≤ t) (huv : u ≤ v) (hv : 2 * v ≤ t) :
    (traceInBasis e (A ^ (t - v) * M * A ^ v * M)).re ≤
      (traceInBasis e (A ^ (t - u) * M * A ^ u * M)).re := by
  let c (ij : ι × ι) := Complex.normSq ⟪e ij.2, M (e ij.1)⟫_ℂ
  have hc (ij : ι × ι) : 0 ≤ c ij := Complex.normSq_nonneg _
  have hcs (ij : ι × ι) : c (ij.2, ij.1) = c ij := by
    rcases ij with ⟨i, j⟩
    change Complex.normSq ⟪e i, M (e j)⟫_ℂ = Complex.normSq ⟪e j, M (e i)⟫_ℂ
    have h := M.adjoint_inner_right (e i) (e j)
    rw [hM] at h
    rw [h, ← inner_conj_symm (𝕜 := ℂ) (e j) (M (e i))]
    exact (Complex.normSq_conj _).symm
  obtain ⟨hsu, htu⟩ := trace_expansion A M e ev he hs hM
    (a := t - u) (b := u) (by omega)
  obtain ⟨hsv, htv⟩ := trace_expansion A M e ev he hs hM
    (a := t - v) (b := v) (by omega)
  rw [htv, htu]
  exact weighted_power_sum_mono ev c (fun i => (he i).1.1) hc hcs huv hv hsu hsv

end SigmaModel.PointAxial
