module

public import Phi44.Proofs.S1314.Cubic.WickTensor
public import Phi44.Proofs.S1314.Cubic.ReferenceTranslation
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete

/-!
# Fourier calculation for the three-index kernel

The tensor plane waves diagonalize both the resolvent and the triple
covariance. Their normalization and the zero-momentum constraint are
those of lines 4796 and 4853.
-/

open Matrix Complex Finset
open scoped Matrix ComplexConjugate Kronecker

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

@[expose] public noncomputable def cubicTensorWave
    (p x : TorusSite N × TorusSite N × TorusSite N) : ℂ :=
  formWave p.1 x.1 * formWave p.2.1 x.2.1 * formWave p.2.2 x.2.2

@[expose] public noncomputable def cubicTensorTransform
    (f : TorusSite N × TorusSite N × TorusSite N → ℂ) (p : TorusSite N × TorusSite N × TorusSite N) : ℂ :=
  ∑ x, f x * conj (cubicTensorWave p x)

omit [NeZero N] in
private theorem cubic_wave_conj (p x : TorusSite N) :
    conj (formWave p x) = Complex.exp (-(wavePhase p x * Complex.I)) := by
  simp only [formWave, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]

private theorem cubic_wave_pair (p q : TorusSite N) :
    ∑ x, formWave p x * conj (formWave q x) = if p = q then (N : ℂ) ^ 4 else 0 := by
  simp only [cubic_wave_conj]
  exact (torusFourier N).1 p q

private theorem cubic_wave_reciprocal (p x : TorusSite N) : formWave p x = formWave x p := by
  simp only [formWave_char, mul_comm]

private theorem cubicTensorWave_reciprocal (p x : TorusSite N × TorusSite N × TorusSite N) :
    cubicTensorWave p x = cubicTensorWave x p := by
  unfold cubicTensorWave
  rw [cubic_wave_reciprocal p.1 x.1, cubic_wave_reciprocal p.2.1 x.2.1, cubic_wave_reciprocal p.2.2 x.2.2]

public theorem cubic_tensorWave_orthogonal (p q : TorusSite N × TorusSite N × TorusSite N) :
    ∑ x, cubicTensorWave p x * conj (cubicTensorWave q x) = if p = q then (N : ℂ) ^ 12 else 0 := by
  rcases q with ⟨u, v, w⟩
  rcases p with ⟨p, q, r⟩
  simp only [Fintype.sum_prod_type, cubicTensorWave, map_mul, Prod.mk.injEq]
  calc
    _ = (∑ x, formWave p x * conj (formWave u x)) *
        (∑ x, formWave q x * conj (formWave v x)) * (∑ x, formWave r x * conj (formWave w x)) := by
      let a (x : TorusSite N) := formWave p x * conj (formWave u x)
      let b (y : TorusSite N) := formWave q y * conj (formWave v y)
      let c (z : TorusSite N) := formWave r z * conj (formWave w z)
      have h (x y z : TorusSite N) : (formWave p x * formWave q y * formWave r z) *
        (conj (formWave u x) * conj (formWave v y) * conj (formWave w z)) = a x * b y * c z := by
        dsimp [a, b, c]
        ring
      simp only [h, ← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    _ = _ := by
      rw [cubic_wave_pair, cubic_wave_pair, cubic_wave_pair]
      by_cases hp : p = u <;> by_cases hq : q = v <;> by_cases hr : r = w <;> simp [hp, hq, hr]
      ring

public theorem cubic_tensorFourier_inversion
    (f : TorusSite N × TorusSite N × TorusSite N → ℂ) (x : TorusSite N × TorusSite N × TorusSite N) :
    f x = ((N : ℂ) ^ 12)⁻¹ * ∑ p, cubicTensorTransform f p * cubicTensorWave p x := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have he (y : TorusSite N × TorusSite N × TorusSite N) :
      ∑ p, conj (cubicTensorWave p y) * cubicTensorWave p x = if x = y then (N : ℂ) ^ 12 else 0 := by
    calc
      _ = ∑ p, cubicTensorWave x p * conj (cubicTensorWave y p) := by
        exact sum_congr rfl fun p _ => by
          rw [cubicTensorWave_reciprocal p x, cubicTensorWave_reciprocal p y, mul_comm]
      _ = _ := cubic_tensorWave_orthogonal x y
  unfold cubicTensorTransform
  simp only [Finset.sum_mul]
  rw [sum_comm]
  have h (y : TorusSite N × TorusSite N × TorusSite N) : (∑ p, f y *
      conj (cubicTensorWave p y) * cubicTensorWave p x) =
      f y * (if x = y then (N : ℂ) ^ 12 else 0) := by
    simp only [mul_assoc, ← mul_sum, he]
  simp only [h, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  field_simp

/-- Parseval for the tensor Fourier transform, in sesquilinear form. -/
public theorem cubic_tensorFourier_parseval
    (f g : TorusSite N × TorusSite N × TorusSite N → ℂ) :
    (∑ x, conj (f x) * g x) = ((N : ℂ) ^ 12)⁻¹ *
      ∑ p, conj (cubicTensorTransform f p) * cubicTensorTransform g p := by
  have h (x : TorusSite N × TorusSite N × TorusSite N) :
      conj (f x) * g x = ((N : ℂ) ^ 12)⁻¹ *
        ∑ p, conj (f x) * (cubicTensorTransform g p * cubicTensorWave p x) := by
    rw [cubic_tensorFourier_inversion g x, ← mul_sum]
    ring
  simp only [h, ← mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  rw [sum_comm]
  have hh (p : TorusSite N × TorusSite N × TorusSite N) :
      conj (cubicTensorTransform f p) = ∑ x, conj (f x) * cubicTensorWave p x := by
    simp only [cubicTensorTransform, map_sum, map_mul, Complex.conj_conj]
  simp only [hh, Finset.sum_mul]
  exact sum_congr rfl fun p _ => sum_congr rfl fun x _ => by ring

/-- Each leg of the tensor precision contributes its own eigenvalue. -/
public theorem cubic_tensorMatrix_wave (A : Matrix (TorusSite N) (TorusSite N) ℝ) (u : ℝ)
    (eig : TorusSite N → ℂ)
    (he : ∀ p x, ∑ y, (A x y : ℂ) * formWave p y = eig p * formWave p x)
    (p x : TorusSite N × TorusSite N × TorusSite N) :
    (∑ y, (cubicTensorMatrix A u x y : ℂ) * cubicTensorWave p y) =
      ((u : ℂ) + eig p.1 + eig p.2.1 + eig p.2.2) * cubicTensorWave p x := by
  rcases p with ⟨p, q, r⟩
  rcases x with ⟨x, y, z⟩
  simp only [cubicTensorMatrix, Matrix.add_apply, Matrix.smul_apply, Complex.ofReal_add, Complex.ofReal_mul,
    smul_eq_mul, add_mul, sum_add_distrib, kronecker_apply, Matrix.one_apply, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, Fintype.sum_prod_type, cubicTensorWave,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  have h₁ : (∑ i, (A x i : ℂ) * (formWave p i * formWave q y * formWave r z)) =
      (eig p * formWave p x) * formWave q y * formWave r z := by
    simp only [← mul_assoc, ← sum_mul, he]
  have h₂ : (∑ i, (A y i : ℂ) * (formWave p x * formWave q i * formWave r z)) =
      formWave p x * (eig q * formWave q y) * formWave r z := by
    calc
      _ = ∑ i, formWave p x * ((A y i : ℂ) * formWave q i) * formWave r z :=
        sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [← sum_mul, ← mul_sum, he]
  have h₃ : (∑ i, (A z i : ℂ) * (formWave p x * formWave q y * formWave r i)) =
      formWave p x * formWave q y * (eig r * formWave r z) := by
    simp_rw [mul_left_comm (A z _ : ℂ), mul_assoc, ← mul_sum, he]
  rw [h₁, h₂, h₃]
  ring

end Phi44.Proofs
