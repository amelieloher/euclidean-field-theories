module

public import Phi44.Defs.S1314.Corrector
public import Phi44.Proofs.S1314.TwoGrad.Profiles
import Phi44.Proofs.S1314.TwoGrad.CutEnergySum
import Phi44.Proofs.S1314.TwoGrad.BlockEnergy
import Phi44.Proofs.S1314.TwoGrad.SmoothingDefect
import Phi44.Proofs.S1314.TwoGrad.TransferNorms
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.BochnerBound
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Norms of the tapered block expansion

Line 5197 follows from the volume of the boundary strips and
the operator estimate for the smoothing of block indicators.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace Phi44.Proofs.TwoGrad

private theorem profile_row_moment {I X : Type*} [Fintype I] [Fintype X] {μ : Measure (I → ℝ)}
    (θ : (I → ℝ) → ℂ) (hθ : MemLp θ 2 μ) (p : X → ℝ) :
    (sqNormField μ (fun φ x => (p x : ℂ) * θ φ)).toReal =
      (∑ x, p x ^ 2) * (sqNorm μ θ).toReal := by
  have hp (x : X) := hθ.const_mul (p x : ℂ)
  have hi : (sqNorm μ θ).toReal = _ := OneForm.sqNormReal hθ
  rw [← integral_normsq_field hp, hi, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun φ => by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Finset.sum_mul]

private theorem disjoint_profile_moment {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
    {μ : Measure (I → ℝ)} (θ : (I → ℝ) → Y → ℂ) (hθ : ∀ y, MemLp (fun φ => θ φ y) 2 μ)
    (p : Y → X → ℝ) (hp : ∀ y z, y ≠ z → ∀ x, p y x = 0 ∨ p z x = 0)
    {A : ℝ} (hA : ∀ y, (∑ x, p y x ^ 2) ≤ A) :
    (sqNormField μ (fun φ x => ∑ y, (p y x : ℂ) * θ φ y)).toReal ≤ A * (sqNormField μ θ).toReal := by
  rw [separated_field_sq (fun y φ x => (p y x : ℂ) * θ φ y) (fun y x => (hθ y).const_mul _) ?_,
    field_norm_sum hθ, Finset.mul_sum]
  · refine Finset.sum_le_sum fun y _ => ?_
    rw [profile_row_moment (fun φ => θ φ y) (hθ y) (p y)]
    exact mul_le_mul_of_nonneg_right (hA y) ENNReal.toReal_nonneg
  · intro φ x y z hyz
    exact (hp y z hyz x).imp (fun h => by rw [h, Complex.ofReal_zero, zero_mul])
      (fun h => by rw [h, Complex.ofReal_zero, zero_mul])

/-- The block sum with inward-tapered profiles contracts the
observable norm. Replacing the smoothed block sum costs the
squared boundary fraction plus the squared smoothing defect. -/
public theorem tapered_block_approximation {I : Type*} [Fintype I] {μ : Measure (I → ℝ)}
    {k N : ℕ} [NeZero N] (hN : 1 < N) (r : ℕ) (hr : k = 2 * r)
    (w : ℝ) (hw : 1 ≤ w)
    (θ : (I → ℝ) → TorusSite N → ℂ) (hθ : ∀ y, MemLp (fun φ => θ φ y) 2 μ) :
    let U := (((k + 1 : ℕ) : ℝ)) • blockAvg (k + 1) N
    let B := U * smoothing ((k + 1) * N)
    let V (φ : I → ℝ) (x : TorusSite ((k + 1) * N)) :=
      ∑ y, (innerProfile r w y x : ℂ) * θ φ y
    let V₀ (φ : I → ℝ) (x : TorusSite ((k + 1) * N)) := ∑ y, (B y x : ℂ) * θ φ y
    (sqNormField μ V).toReal ≤ (sqNormField μ θ).toReal ∧
    (sqNormField μ (V - V₀)).toReal ≤
      ((256 * w + 1) / ((k + 1 : ℕ) : ℝ)) * (sqNormField μ θ).toReal := by
  intro U B V V₀
  let L := (k + 1) * N
  let P (y : TorusSite N) (x : TorusSite L) := innerProfile r w y x
  have hP (y z : TorusSite N) (hyz : y ≠ z) (x : TorusSite L) : P y x = 0 ∨ P z x = 0 :=
    innerProfile_disjoint_at r w hyz x
  have h₁ := disjoint_profile_moment θ hθ P hP (fun y => innerProfile_normSq_le (k := k) r (by linarith) y)
  constructor
  · simpa only [one_mul] using h₁
  let D (y : TorusSite N) (x : TorusSite L) := P y x - U y x
  have hD (y : TorusSite N) (x : TorusSite L) (hx : ¬inBlock (k + 1) y x) : D y x = 0 := by
    have hp : P y x = 0 := by
      by_contra hn
      exact hx (innerProfile_inBlock hr w y x hn)
    have hu : U y x = 0 := by simp [U, blockAvg, hx]
    change P y x - U y x = 0
    rw [hp, hu, sub_self]
  have hDj (y z : TorusSite N) (hyz : y ≠ z) (x : TorusSite L) : D y x = 0 ∨ D z x = 0 := by
    obtain ⟨⟨t, p⟩, rfl⟩ := (blockPoint_bijective r).surjective x
    have he (z : TorusSite N) : inBlock (k + 1) z (blockPoint r t p) → t = z := by
      rintro hb
      obtain ⟨q, hq⟩ := (inBlock_iff_coordinates hr _ _).mp hb
      exact (congrArg Prod.fst ((blockPoint_bijective r).injective (a₁ := (z,q)) (a₂ := (t,p)) hq)).symm
    by_cases h : t = y
    · exact Or.inr (hD z _ fun hh => hyz (h.symm.trans (he z hh)))
    · exact Or.inl (hD y _ fun hh => h (he y hh))
  have hDr (y) : normSqSites (D y) ≤ 128 * w / ((k + 1 : ℕ) : ℝ) :=
    innerProfile_indicator_error hr hw y
  let E (φ : I → ℝ) (x : TorusSite L) := ∑ y, (D y x : ℂ) * θ φ y
  let F (φ : I → ℝ) (x : TorusSite L) := ∑ y, (((U - B)ᵀ x y : ℝ) : ℂ) * θ φ y
  have hE := disjoint_profile_moment θ hθ D hDj hDr
  have hF := field_matrix_norm_le (U - B)ᵀ θ hθ le_rfl
  have hFs := block_smoothing_defect_sq_le hN r hr
  have hX : V - V₀ = fun φ x => E φ x + F φ x := by
    funext φ x
    change (∑ y, (P y x : ℂ) * θ φ y) - (∑ y, (B y x : ℂ) * θ φ y) =
      (∑ y, (D y x : ℂ) * θ φ y) + (∑ y, (((U - B)ᵀ x y : ℝ) : ℂ) * θ φ y)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    simp only [D, Matrix.transpose_apply, Matrix.sub_apply, Complex.ofReal_sub]
    ring
  have hEm (x : TorusSite L) : MemLp (fun φ => E φ x) 2 μ :=
    memLp_finsetSum _ fun y _ => (hθ y).const_mul _
  have hn := sqNormField_add_le E F hEm hF.1
  have hA : 2 * sqNormField μ E ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (sqNormField_ne_top hEm)
  have hB : 2 * sqNormField μ F ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (sqNormField_ne_top hF.1)
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA, hB⟩) hn
  rw [ENNReal.toReal_add hA hB, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hh
  rw [hX]
  refine hh.trans ?_
  have hFx := hF.2.trans (mul_le_mul_of_nonneg_right hFs ENNReal.toReal_nonneg)
  calc
    _ ≤ 2 * (128 * w / ((k + 1 : ℕ) : ℝ) * (sqNormField μ θ).toReal) +
        2 * (1 / (2 * ((k + 1 : ℕ) : ℝ)) * (sqNormField μ θ).toReal) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num))
        (mul_le_mul_of_nonneg_left hFx (by norm_num))
    _ = _ := by ring

end Phi44.Proofs.TwoGrad
