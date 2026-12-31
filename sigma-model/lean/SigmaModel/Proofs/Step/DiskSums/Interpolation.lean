module

public import SigmaModel.Defs.Step.Restore

/-! Three guarded strengths interpolate the integer powers in the restored polynomials
(L7017–L7019). -/

public section

namespace SigmaModel.DiskSums

/-- Three strengths in the closed radius-b/4 disk. -/
@[expose] noncomputable def strengthNode (b : ℝ) (i : Fin 3) : ℂ :=
  b * (![3 / 4, 1, 5 / 4] : Fin 3 → ℂ) i

/-- Lagrange coefficients after multiplication by the strength. -/
@[expose] noncomputable def strengthWeight (b : ℝ) (B : ℂ) (i : Fin 3) : ℂ :=
  let s := B / (b : ℂ)
  (![3 / 4 / s * 8 * (s - 1) * (s - 5 / 4),
      1 / s * (-16) * (s - 3 / 4) * (s - 5 / 4),
      5 / 4 / s * 8 * (s - 3 / 4) * (s - 1)] : Fin 3 → ℂ) i

theorem strengthNode_guard {b : ℝ} (hb : 0 ≤ b) (i : Fin 3) :
    ‖strengthNode b i - (b : ℂ)‖ ≤ b / 4 := by
  fin_cases i
  · change ‖strengthNode b 0 - (b : ℂ)‖ ≤ b / 4
    have he : strengthNode b 0 - (b : ℂ) = ((-b / 4 : ℝ) : ℂ) := by
      simp [strengthNode]
      ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : -b / 4 ≤ 0)]
    linarith
  · simp [strengthNode]
    positivity
  · change ‖strengthNode b 2 - (b : ℂ)‖ ≤ b / 4
    have he : strengthNode b 2 - (b : ℂ) = ((b / 4 : ℝ) : ℂ) := by
      simp [strengthNode]
      ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem strengthWeight_holo {b : ℝ} {B : ℂ → ℂ} {U : Set ℂ}
    (hB : DifferentiableOn ℂ B U) (hn : ∀ z ∈ U, B z ≠ 0)
    (hb : b ≠ 0) (i : Fin 3) :
    DifferentiableOn ℂ (fun z => strengthWeight b (B z) i) U := by
  have hd : DifferentiableOn ℂ (fun z => B z / (b : ℂ)) U :=
    hB.div_const _
  have hn' : ∀ z ∈ U, B z / (b : ℂ) ≠ 0 :=
    fun z hz => div_ne_zero (hn z hz) (by exact_mod_cast hb)
  fin_cases i <;>
    refine ((((differentiableOn_const _).div hd hn').mul (differentiableOn_const _)).mul
      (hd.sub (differentiableOn_const _))).mul (hd.sub (differentiableOn_const _))

private theorem interpolate_power {b : ℝ} (hb : b ≠ 0) {B : ℂ} (hB : B ≠ 0)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    (∑ i, strengthWeight b B i * strengthNode b i ^ ((p.2 : ℤ) - p.1)) =
      B ^ ((p.2 : ℤ) - p.1) := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  simp [polyOrders] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp [Fin.sum_univ_three, strengthNode, strengthWeight] <;>
    field_simp <;> ring

/-- The full polynomial family at any nonzero strength is a finite linear combination
of its values at three fixed nearby strengths. -/
theorem polyRaw_interpolate {n : ℕ} (R : Restoration ℂ n)
    {b : ℝ} {B : ℂ} (hb : b ≠ 0) (hB : B ≠ 0)
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    R.polyRaw B Y P E V = ∑ i, strengthWeight b B i *
      R.polyRaw (strengthNode b i) Y P E V := by
  classical
  unfold Restoration.polyRaw
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, interpolate_power hb hB p hp]

end SigmaModel.DiskSums
