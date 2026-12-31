module

public import Phi44Eps.Proofs.S9.Transfer.System
import Phi44Eps.Proofs.S9.BackwardPath.System
import Phi44Eps.Proofs.S9.PathPosed.Kernels
import Phi44Eps.Proofs.S5.FiniteSet.Groups

/-!
# The kernel of the response

The response `Q_u ∂²W̄_u(h) v` is dominated by an exponentially decaying kernel which does not depend on the source `h` (`exists_kernel`). So it preserves the decay `⟨x⟩^{-n}` of a direction (`respKernel_isMajorant`).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

variable {X I : Type}

/-- The kernel `K_i e^{-t_i|x-y|}`. -/
@[expose] noncomputable def respKernel (B : BackwardSystem X) (D : LawData X I) (K t : I → ℝ) (x : X) (j : I × Site) : ℝ≥0∞ := ENNReal.ofReal (K j.1 * Real.exp (-(t j.1 * ‖B.pos x - B.pos (D.ρ j)‖)))

private theorem tsum_shift {c : ℝ} (hc : 0 < c) : ∃ T : ℝ, 0 ≤ T ∧ ∀ y : Site, ∑' z : Site, ENNReal.ofReal (Real.exp (-(c * siteNorm (z - y)))) ≤ ENNReal.ofReal T := by
  have h := FiniteSet.tsum_exp_siteNorm_lt_top hc
  refine ⟨(∑' z : Site, ENNReal.ofReal (Real.exp (-(c * siteNorm z)))).toReal, ENNReal.toReal_nonneg, fun y => ?_⟩
  rw [ENNReal.ofReal_toReal h.ne]
  exact ((Equiv.subRight y).tsum_eq fun z => ENNReal.ofReal (Real.exp (-(c * siteNorm z)))).le

variable [Fintype I] {B : BackwardSystem X} {a b : ℝ} {D : LawData X I}

theorem IsLawSystem.exists_kernel (H : IsLawSystem B a b D) : ∃ K t : I → ℝ, (∀ i, 0 ≤ K i) ∧ (∀ i, 0 < t i) ∧ ∀ u ∈ Set.Icc a b, ∀ h, Grows (posWeight B) h → ∀ (v : X → ℝ) (x : X) (i : I),
    ∑' p : Site × Site, ENNReal.ofReal |D.q u x (i, p.1) / u * (D.κ i * D.cov i u (PathPosed.lawSource D.ρ D.κ i h) p.1 p.2 * PathPosed.lawSource D.ρ D.κ i v p.2)| ≤
      ∑' y, respKernel B D K t x (i, y) * ENNReal.ofReal |v (D.ρ (i, y))| := by
  choose C c hC hc hcov using H.exists_cov_le
  choose T hT hTs using fun i => tsum_shift (half_pos (hc i))
  have ha := H.pos_start
  have hC₀ := H.const_nonneg
  refine ⟨fun i => D.C₀ / a * (|D.κ i| * C i * |D.κ i|) * T i, fun i => min (D.s i) (c i / 2 / D.e i), fun i => ?_, fun i => lt_min (H.rate_pos i) (div_pos (half_pos (hc i)) (H.scale_pos i)), fun u hu h hh v x i => ?_⟩
  · have := hC i
    have := hT i
    positivity
  set t := min (D.s i) (c i / 2 / D.e i) with ht
  have ht0 : 0 < t := lt_min (H.rate_pos i) (div_pos (half_pos (hc i)) (H.scale_pos i))
  have hu0 := H.pos hu
  have hCi := hC i
  have key (z y : Site) : |D.q u x (i, z) / u * (D.κ i * D.cov i u (PathPosed.lawSource D.ρ D.κ i h) z y * PathPosed.lawSource D.ρ D.κ i v y)| ≤
      D.C₀ / a * (|D.κ i| * C i * |D.κ i|) * Real.exp (-(t * ‖B.pos x - B.pos (D.ρ (i, y))‖)) * |v (D.ρ (i, y))| * Real.exp (-(c i / 2 * siteNorm (z - y))) := by
    have h1 := H.coeff_le u hu x i z
    have h2 := hcov i u hu _ (H.isSource i hh) z y
    have h3 : Real.exp (-(D.s i * ‖B.pos x - B.pos (D.ρ (i, z))‖)) * Real.exp (-(c i * siteNorm (z - y))) ≤ Real.exp (-(t * ‖B.pos x - B.pos (D.ρ (i, y))‖)) * Real.exp (-(c i / 2 * siteNorm (z - y))) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h4 := norm_sub_le_norm_sub_add_norm_sub (B.pos x) (B.pos (D.ρ (i, z))) (B.pos (D.ρ (i, y)))
      rw [H.pos_sub] at h4
      have h5 : t * ‖B.pos x - B.pos (D.ρ (i, z))‖ ≤ D.s i * ‖B.pos x - B.pos (D.ρ (i, z))‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      have h6 : t * (D.e i * siteNorm (z - y)) ≤ c i / 2 * siteNorm (z - y) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (le_div_iff₀ (H.scale_pos i)).1 (min_le_right _ _)
      nlinarith [mul_le_mul_of_nonneg_left h4 ht0.le]
    have h7 : |D.q u x (i, z)| / u ≤ D.C₀ / a * Real.exp (-(D.s i * ‖B.pos x - B.pos (D.ρ (i, z))‖)) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) h1 ha hu.1
    rw [abs_mul, abs_div, abs_of_pos hu0, abs_mul, abs_mul, PathPosed.lawSource, abs_mul]
    calc _ ≤ D.C₀ / a * Real.exp (-(D.s i * ‖B.pos x - B.pos (D.ρ (i, z))‖)) * (|D.κ i| * (C i * Real.exp (-(c i * siteNorm (z - y)))) * (|D.κ i| * |v (D.ρ (i, y))|)) := by gcongr
      _ = D.C₀ / a * (|D.κ i| * C i * |D.κ i|) * |v (D.ρ (i, y))| * (Real.exp (-(D.s i * ‖B.pos x - B.pos (D.ρ (i, z))‖)) * Real.exp (-(c i * siteNorm (z - y)))) := by ring
      _ ≤ D.C₀ / a * (|D.κ i| * C i * |D.κ i|) * |v (D.ρ (i, y))| * (Real.exp (-(t * ‖B.pos x - B.pos (D.ρ (i, y))‖)) * Real.exp (-(c i / 2 * siteNorm (z - y)))) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun y => ?_
  refine (ENNReal.tsum_le_tsum fun z => ENNReal.ofReal_le_ofReal (key z y)).trans ?_
  have hA : 0 ≤ D.C₀ / a * (|D.κ i| * C i * |D.κ i|) * Real.exp (-(t * ‖B.pos x - B.pos (D.ρ (i, y))‖)) * |v (D.ρ (i, y))| := by positivity
  simp only [ENNReal.ofReal_mul hA]
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (hTs i y) _).trans_eq ?_
  have hTi := hT i
  rw [respKernel, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Uniform summability of `e^{-t|x-ρ(i,y)|}`. -/
private theorem IsLawSystem.tsum_exp_le (H : IsLawSystem B a b D) (i : I) {t : ℝ} (ht : 0 < t) : ∃ T : ℝ, 0 ≤ T ∧ ∀ x : X, ∑' y : Site, ENNReal.ofReal (Real.exp (-(t * ‖B.pos x - B.pos (D.ρ (i, y))‖))) ≤ ENNReal.ofReal T := by
  have he := H.scale_pos i
  obtain ⟨T, hT, hTs⟩ := tsum_shift (c := t * D.e i / 2) (by positivity)
  refine ⟨Real.exp (t / 2) * T, by positivity, fun x => ?_⟩
  have hbd : BddBelow (Set.range fun y : Site => ‖B.pos x - B.pos (D.ρ (i, y))‖) := ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩
  obtain ⟨y₀, hy₀⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ y : Site, ‖B.pos x - B.pos (D.ρ (i, y))‖))
  refine (ENNReal.tsum_le_tsum fun y => ENNReal.ofReal_le_ofReal (q := Real.exp (t / 2) * Real.exp (-(t * D.e i / 2 * siteNorm (y - y₀)))) ?_).trans ?_
  · rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := ciInf_le hbd y
    have h2 := norm_sub_le_norm_sub_add_norm_sub (B.pos (D.ρ (i, y))) (B.pos x) (B.pos (D.ρ (i, y₀)))
    rw [H.pos_sub, norm_sub_rev (B.pos (D.ρ (i, y)))] at h2
    nlinarith [mul_le_mul_of_nonneg_left (show D.e i * siteNorm (y - y₀) ≤ 2 * ‖B.pos x - B.pos (D.ρ (i, y))‖ + 1 by linarith) ht.le]
  · simp only [ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (hTs y₀) _

/-- The weight `⟨x⟩^{-n}`. -/
@[expose] noncomputable def decayWeight (B : BackwardSystem X) (n : ℕ) (x : X) : ℝ := (posWeight B x ^ n)⁻¹

theorem decayWeight_pos (B : BackwardSystem X) (n : ℕ) (x : X) : 0 < decayWeight B n x := inv_pos.2 (pow_pos (posWeight_pos B x) n)

theorem IsLawSystem.respKernel_isMajorant (H : IsLawSystem B a b D) {K t : I → ℝ} (hK : ∀ i, 0 ≤ K i) (ht : ∀ i, 0 < t i) (n : ℕ) : ∃ S : ℝ, IsMajorant (decayWeight B n) D.ρ (respKernel B D K t) S := by
  choose T hT hTs using fun i => H.tsum_exp_le i (half_pos (ht i))
  let C (i : I) : ℝ := n.factorial * ((t i / 2)⁻¹) ^ n * Real.exp (t i / 2)
  have hC (i : I) : 0 ≤ C i := by have := ht i; positivity
  refine ⟨∑ i, K i * C i * T i + 1, decayWeight_pos B n, ?_, fun x => ?_⟩
  · have : 0 ≤ ∑ i, K i * C i * T i := Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hK i) (hC i)) (hT i)
    linarith
  have hw := decayWeight_pos B n x
  rw [ENNReal.tsum_prod', tsum_fintype]
  have h1 (i : I) : ∑' y, respKernel B D K t x (i, y) * ENNReal.ofReal (decayWeight B n (D.ρ (i, y))) ≤ ENNReal.ofReal (K i * C i * T i * decayWeight B n x) := by
    have hA : 0 ≤ K i * C i * decayWeight B n x := mul_nonneg (mul_nonneg (hK i) (hC i)) hw.le
    calc _ ≤ ∑' y, ENNReal.ofReal (K i * C i * decayWeight B n x) * ENNReal.ofReal (Real.exp (-(t i / 2 * ‖B.pos x - B.pos (D.ρ (i, y))‖))) := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          rw [respKernel, ← ENNReal.ofReal_mul (mul_nonneg (hK i) (Real.exp_pos _).le), ← ENNReal.ofReal_mul hA]
          refine ENNReal.ofReal_le_ofReal ?_
          set d := ‖B.pos x - B.pos (D.ρ (i, y))‖ with hd
          have hd0 : 0 ≤ d := norm_nonneg _
          have h2 := exp_le_pow (half_pos (ht i)) hd0 n
          have h3 : decayWeight B n (D.ρ (i, y)) ≤ decayWeight B n x * (1 + d) ^ n := by
            have h4 : posWeight B x ≤ posWeight B (D.ρ (i, y)) * (1 + d) := by
              have h5 := norm_le_norm_add_norm_sub' (B.pos x) (B.pos (D.ρ (i, y)))
              have h6 := norm_nonneg (B.pos (D.ρ (i, y)))
              unfold posWeight
              nlinarith
            have hx := posWeight_pos B x
            have hy := posWeight_pos B (D.ρ (i, y))
            rw [decayWeight, decayWeight, inv_mul_eq_div, le_div_iff₀ (pow_pos hx n), inv_mul_le_iff₀ (pow_pos hy n), ← mul_pow]
            exact pow_le_pow_left₀ hx.le h4 n
          have h7 : Real.exp (-(t i * d)) = Real.exp (-(t i / 2 * d)) * Real.exp (-(t i / 2 * d)) := by rw [← Real.exp_add]; ring_nf
          have h8 : 0 < (1 + d) ^ n := by positivity
          have hKi := hK i
          calc _ ≤ K i * Real.exp (-(t i * d)) * (decayWeight B n x * (1 + d) ^ n) := mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = K i * Real.exp (-(t i / 2 * d)) * decayWeight B n x * (1 + d) ^ n * Real.exp (-(t i / 2 * d)) := by rw [h7]; ring
            _ ≤ K i * Real.exp (-(t i / 2 * d)) * decayWeight B n x * (1 + d) ^ n * (C i * ((1 + d) ^ n)⁻¹) := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = _ := by field_simp
      _ = ENNReal.ofReal (K i * C i * decayWeight B n x) * ∑' y, ENNReal.ofReal (Real.exp (-(t i / 2 * ‖B.pos x - B.pos (D.ρ (i, y))‖))) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (K i * C i * decayWeight B n x) * ENNReal.ofReal (T i) := mul_le_mul_right (hTs i x) _
      _ = _ := by rw [← ENNReal.ofReal_mul hA]; congr 1; ring
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (mul_nonneg (mul_nonneg (hK i) (hC i)) (hT i)) hw.le, ← Finset.sum_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hw.le)

end Phi44Eps.Proofs.Transfer
