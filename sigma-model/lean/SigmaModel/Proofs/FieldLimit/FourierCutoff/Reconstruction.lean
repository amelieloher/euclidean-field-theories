module

public import SigmaModel.Statements.Bg.Paths.Basic

/-! # Finite real Fourier reconstruction (L8299–L8304). -/

public section

namespace SigmaModel.FieldFourierCutoff

open Bg
open scoped ENNReal

noncomputable section

abbrev Mode := Fin 2 → ℤ

/-- Reassemble real and imaginary sample coordinates of one Fourier mode. -/
def sampleMode {n k : ℕ} {I : Finset Mode} (e : Fin k ≃ I × Fin 2)
    (v : EuclideanSpace ℝ (Fin k × Fin n)) (m : I) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun c => Complex.mk (v (e.symm (m, 0), c)) (v (e.symm (m, 1), c))

private theorem sampleMode_add {n k : ℕ} {I : Finset Mode} (e : Fin k ≃ I × Fin 2)
    (v w : EuclideanSpace ℝ (Fin k × Fin n)) (m : I) :
    sampleMode e (v + w) m = sampleMode e v m + sampleMode e w m := by
  ext c
  apply Complex.ext <;> rfl

private theorem sampleMode_smul {n k : ℕ} {I : Finset Mode} (e : Fin k ≃ I × Fin 2)
    (r : ℝ) (v : EuclideanSpace ℝ (Fin k × Fin n)) (m : I) :
    sampleMode e (r • v) m = r • sampleMode e v m := by
  ext c
  apply Complex.ext <;> simp [sampleMode, Complex.mul_re, Complex.mul_im]

private theorem sampleMode_norm {n k : ℕ} {I : Finset Mode} (e : Fin k ≃ I × Fin 2)
    (v : EuclideanSpace ℝ (Fin k × Fin n)) :
    ∑ m : I, ‖sampleMode e v m‖ ^ 2 = ‖v‖ ^ 2 := by
  classical
  simp only [EuclideanSpace.norm_sq_eq, sampleMode,
    Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
  simp_rw [← pow_two]
  rw [Fintype.sum_prod_type]
  rw [← (Equiv.sum_comp e.symm (fun i : Fin k => ∑ c : Fin n, v (i, c) ^ 2))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro m _
  rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]

/-- Store finitely many complex modes in the weighted coefficient space. -/
def reconstructionLinear {n k : ℕ} {I : Finset Mode} (e : Fin k ≃ I × Fin 2)
    (w : Mode → ℝ) : EuclideanSpace ℝ (Fin k × Fin n) →ₗ[ℝ] FourierSpace n where
  toFun v := ∑ m : I, lp.single 2 (m : Mode) (w m • sampleMode e v m)
  map_add' v u := by
    simp only [sampleMode_add, smul_add, lp.single_add, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [sampleMode_smul, RingHom.id_apply, smul_comm (w _) r, lp.single_smul,
      Finset.smul_sum]

theorem reconstructionLinear_apply {n k : ℕ} {I : Finset Mode} (e : Fin k ≃ I × Fin 2)
    (w : Mode → ℝ) (v : EuclideanSpace ℝ (Fin k × Fin n)) (m : Mode) :
    reconstructionLinear e w v m =
      if h : m ∈ I then w m • sampleMode e v ⟨m, h⟩ else 0 := by
  classical
  change (∑ i : I, lp.single 2 (i : Mode) (w i • sampleMode e v i) : FourierSpace n) m = _
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Pi.single_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨m, h⟩ : I)]
    · simp
    · intro b _ hb
      have : (b : Mode) ≠ m := fun he => hb (Subtype.ext he)
      simp [Ne.symm this]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have : (b : Mode) ≠ m := fun he => h (he ▸ b.property)
    simp [Ne.symm this]

private theorem reconstructionLinear_norm {n k : ℕ} {I : Finset Mode}
    (e : Fin k ≃ I × Fin 2) (w : Mode → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ m, |w m| ≤ D) (v : EuclideanSpace ℝ (Fin k × Fin n)) :
    ‖reconstructionLinear e w v‖ ≤ D * ‖v‖ := by
  classical
  have hs := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (reconstructionLinear e w v)
  norm_num [Real.rpow_natCast] at hs
  have hz : ∀ m ∉ I, ‖reconstructionLinear e w v m‖ ^ 2 = 0 := by
    intro m hm
    simp [reconstructionLinear_apply, hm]
  rw [tsum_eq_sum hz] at hs
  have hb : ‖reconstructionLinear e w v‖ ^ 2 ≤ (D * ‖v‖) ^ 2 := by
    rw [hs, mul_pow, ← sampleMode_norm e v, Finset.mul_sum, Finset.univ_eq_attach]
    rw [← Finset.sum_attach I]
    apply Finset.sum_le_sum
    intro m _
    rw [reconstructionLinear_apply, dite_eq_left m.property, norm_smul, mul_pow,
      Real.norm_eq_abs]
    gcongr
    exact hw _
  nlinarith [norm_nonneg (reconstructionLinear e w v), mul_nonneg hD (norm_nonneg v)]

/-- Uniformly bounded reconstruction using an arbitrary bounded scalar multiplier. -/
def reconstruction {n k : ℕ} {I : Finset Mode} (e : Fin k ≃ I × Fin 2)
    (w : Mode → ℝ) {D : ℝ} (hD : 0 ≤ D) (hw : ∀ m, |w m| ≤ D) :
    EuclideanSpace ℝ (Fin k × Fin n) →L[ℝ] FourierSpace n :=
  (reconstructionLinear e w).mkContinuous D (reconstructionLinear_norm e w hD hw)

theorem reconstruction_norm {n k : ℕ} {I : Finset Mode} (e : Fin k ≃ I × Fin 2)
    (w : Mode → ℝ) {D : ℝ} (hD : 0 ≤ D) (hw : ∀ m, |w m| ≤ D) :
    ‖reconstruction (n := n) e w hD hw‖ ≤ D :=
  LinearMap.mkContinuous_norm_le _ hD _

theorem reconstruction_apply {n k : ℕ} {I : Finset Mode} (e : Fin k ≃ I × Fin 2)
    (w : Mode → ℝ) {D : ℝ} (hD : 0 ≤ D) (hw : ∀ m, |w m| ≤ D)
    (v : EuclideanSpace ℝ (Fin k × Fin n)) (m : Mode) :
    reconstruction e w hD hw v m =
      if h : m ∈ I then w m • sampleMode e v ⟨m, h⟩ else 0 :=
  reconstructionLinear_apply e w v m

theorem sampleMode_apply {n k : ℕ} {I : Finset Mode} (e : Fin k ≃ I × Fin 2)
    (v : EuclideanSpace ℝ (Fin k × Fin n)) (m : I) (c : Fin n) :
    sampleMode e v m c = Complex.mk (v (e.symm (m, 0), c)) (v (e.symm (m, 1), c)) :=
  by simp [sampleMode]

end

end SigmaModel.FieldFourierCutoff

