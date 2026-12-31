module

public import Phi44.Proofs.S7.Capacity.ExtensionConstant
public import Phi44.Proofs.S7.Capacity.Envelope
public import Phi44.Proofs.S7.Capacity.Phase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oscillation estimates for the extension

Paper lines 1064–1076. Subtract the coarse field at the observation
site before applying the kernel estimates. Constant modes cancel
in every difference.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- A constant row total lets the matrix row act just on the coarse
oscillation, apart from the scalar error in that row total. -/
public theorem capacity_extension_oscillation_of (hT : GaussianReference.planeWave.Stmt)
    {r : ℝ} (hr : 0 < r) :
    ∃ C > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N], Odd b →
    ∀ (S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ), IsConvolution S →
      IsUnit (S + (blockAvg b N)ᵀ * blockAvg b N).det →
      let J := capacityExtensionMatrix S
      let mass := (b : ℝ) ^ 2 * ∑ z, S 0 z
      |mass| ≤ 1 / 2 →
      ∀ (x : TorusSite N) (u : Site) (B : ℝ), 0 ≤ B →
      let K (v : Site) (z : TorusSite N) := (b : ℝ) * J (capacityOffsetSite b x v) z
      (∀ y, |K u y| ≤ B * Real.exp (-r * torusDist x y)) →
      (∀ v, capacityOffsetSize v ≤ b →
        (∀ y, |K (u + v) y - K u y| ≤ B * (capacityOffsetSize v / b) * Real.exp (-r * torusDist x y)) ∧
        ∀ w, capacityOffsetSize w ≤ b → ∀ y,
          |K (u + w + v) y - K (u + w) y - (K (u + v) y - K u y)| ≤
            B * (capacityOffsetSize v / b) * Real.sqrt (capacityOffsetSize w / b) *
              Real.exp (-r * torusDist x y)) →
      ∀ h : TorusField N,
      let F (v : Site) := (b : ℝ) * (J *ᵥ h) (capacityOffsetSite b x v)
      |F u - h x| ≤ C * B * capacityOscillation r h x + 2 * |mass| * |h x| ∧
      ∀ v, capacityOffsetSize v ≤ b →
        |F (u + v) - F u| ≤ C * B * (capacityOffsetSize v / b) * capacityOscillation r h x ∧
        ∀ w, capacityOffsetSize w ≤ b →
          |F (u + w + v) - F (u + w) - (F (u + v) - F u)| ≤
            C * B * (capacityOffsetSize v / b) * Real.sqrt (capacityOffsetSize w / b) *
              capacityOscillation r h x := by
  obtain ⟨C, hC, htest⟩ := capacity_oscillation_test hr
  refine ⟨C, hC, ?_⟩
  intro b N _ _ hb S hS hInv J mass hmass x u B hB K hK hD h F
  have hb₀ : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hden : 1 / 2 ≤ 1 + mass := by linarith only [(abs_le.mp hmass).1]
  have hden' : 0 < 1 + mass := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hden
  let G (v : Site) := ∑ z, K v z * (h z - h x)
  have h_const (v : Site) :
      ∑ z, K v z * h x = h x / (1 + mass) := by
    have hh := congrFun (capacity_extension_constant_of hT hb S hS hInv (h x))
      (capacityOffsetSite b x v)
    have hh' : (J *ᵥ (fun _ => h x)) (capacityOffsetSite b x v) =
        h x / ((b : ℝ) * (1 + mass)) := hh
    simp only [Matrix.mulVec, dotProduct] at hh'
    simp only [K, mul_assoc, ← mul_sum, hh']
    field_simp [hb₀, hden'.ne']
  have hsplit (v : Site) : F v = G v + h x / (1 + mass) := by
    simp only [F, G, K, Matrix.mulVec, dotProduct, mul_sum, mul_assoc, mul_sub, sum_sub_distrib]
    rw [show (∑ z, (b : ℝ) * (J (capacityOffsetSite b x v) z * h x)) =
      ∑ z, K v z * h x by simp only [K, mul_assoc], h_const]
    ring
  have hG := htest N h (K u) x B hB hK
  have hscalar : |h x / (1 + mass) - h x| ≤ 2 * |mass| * |h x| := by
    rw [show h x / (1 + mass) - h x = -(mass * h x) / (1 + mass) by
      field_simp [hden'.ne']; ring, abs_div, abs_of_pos hden', abs_neg, abs_mul]
    exact (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num) hden).trans_eq (by ring)
  have hfirst (v w : Site) :
      F v - F w = ∑ z, (K v z - K w z) * (h z - h x) := by
    simp only [hsplit, add_sub_add_right_eq_sub, sub_mul, sum_sub_distrib, G]
  refine ⟨?_, fun v hv => ⟨?_, fun w hw => ?_⟩⟩
  · rw [hsplit, add_sub_assoc]
    exact (abs_add_le ..).trans (add_le_add hG hscalar)
  · rw [hfirst]
    have hn : 0 ≤ capacityOffsetSize v / b := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
    have hh := htest N h (fun z => K (u + v) z - K u z) x (B * (capacityOffsetSize v / b))
      (mul_nonneg hB hn) (hD v hv).1
    exact hh.trans_eq (by ring)
  · rw [hfirst (u + w + v) (u + w), hfirst (u + v) u, ← sum_sub_distrib]
    simp_rw [← sub_mul]
    have hn : 0 ≤ capacityOffsetSize v / b := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
    have hh := htest N h (fun z => K (u + w + v) z - K (u + w) z - (K (u + v) z - K u z)) x
      (B * (capacityOffsetSize v / b) * Real.sqrt (capacityOffsetSize w / b))
      (mul_nonneg (mul_nonneg hB hn) (Real.sqrt_nonneg _)) ((hD v hv).2 w hw)
    exact hh.trans_eq (by ring)

end Phi44.Proofs
